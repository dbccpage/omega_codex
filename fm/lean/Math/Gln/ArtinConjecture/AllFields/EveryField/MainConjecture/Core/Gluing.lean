import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EF.MC.CoreGluing
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Gal Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {n c : ℕ} {R I : Type} [CommRing R] {𝔞 : Ideal R} {t : Fin n → R} {a b : Mat n R}
  {S : K.Lev} {P : Rep p n R} {g : 𝔾 p}

def One (𝔞 : Ideal R) (a : Mat n R) : Prop := ∀ i k, (a - 1) i k ∈ 𝔞
theorem one_iff : One 𝔞 a ↔ a.map (Ideal.Quotient.mk 𝔞) = 1 := by
  rw [← Matrix.map_one (Ideal.Quotient.mk 𝔞) (map_zero _) (map_one _), ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq.symm
theorem One.mul_iff (h : One 𝔞 a) : One 𝔞 (triangularAlgebraMul t a b) ↔ One 𝔞 b := by rw [one_iff, map_orderMul, one_iff.1 h, one_orderMul, one_iff]
theorem one_one : One 𝔞 (1 : Mat n R) := by simp [One]

variable [IsCNL R]
theorem One.unit (h : One (maximalIdeal R) a) (t) : IsUnit (Ot.of t a) := by
  rw [Ot.isUnit_iff, ← isUnit_map_iff (residue R), RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, show a.map (residue R) = 1 from one_iff.1 h]
  simp
theorem One.cancel (h : One (maximalIdeal R) a) {b'} (e : triangularAlgebraMul t a b = triangularAlgebraMul t a b') : b = b' :=
  (h.unit t).mul_left_cancel (b := Ot.of t b) (c := Ot.of t b') e

section
variable {N} (h : IsRep E K.G N P)
include h
theorem x_one : P.x 1 = 1 := One.cancel (t := P.t) (h.x_mem 1 (one_mem _)) (by rw [← h.mul _ (one_mem _) _ (one_mem _)]; simp)
def trivialModIdealSubgroup (𝔞 : Ideal R) : Subgroup K.G where
  carrier := {g | One 𝔞 (P.x g)}
  one_mem' := by simp [x_one h, one_one]
  mul_mem' {g k} a b := by simpa [h.mul _ g.2 _ k.2, One.mul_iff a] using b
  inv_mem' {g} a := (One.mul_iff (t := P.t) a).1 (by rw [← h.mul _ g.2 _ g⁻¹.2]; simp [x_one h, one_one])
theorem vanishes_conj {g : K.G} (d : P.IsOneMod 𝔞 g) (k : K.G) : P.IsOneMod 𝔞 (k⁻¹ * g * k : K.G) := one_iff.2 <| by
  rw [Subgroup.coe_mul, h.mul _ (Subtype.prop _) _ k.2, Subgroup.coe_mul, h.mul _ k⁻¹.2 _ g.2, map_orderMul, map_orderMul, one_iff.1 d, orderMul_one,
    ← map_orderMul, ← h.mul _ k⁻¹.2 _ k.2]
  simp [x_one h]
end

variable [Algebra ℤ_[p] R]
theorem x_congr (h : IsTuple S P) {k} (hg : g ∈ K.G) (e : toAbsoluteGalois p k = toAbsoluteGalois p g) : P.x k = P.x g := by
  obtain ⟨u, rfl⟩ : ∃ u, k = g * u := ⟨g⁻¹ * k, by simp⟩
  rw [map_mul, mul_eq_left] at e
  suffices P.x u = 1 by rw [h.mul _ hg _ (h.field u e), this, orderMul_one]
  refine sub_eq_zero.1 (Matrix.ext fun i k => (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 fun m => ?_))
  let H := trivialModIdealSubgroup h.toIsRep (maximalIdeal R ^ m)
  have op : IsOpen (H : Set K.G) := H.isOpen_of_mem_nhds (g := 1) <| eventually_all.2 fun i => eventually_all.2 fun k => by
    simpa [x_one h.toIsRep] using isCont_self_iff.1 (h.cont i k) m 1
  obtain ⟨v, hv, rfl⟩ := isFixedField_of_unramOutside h.field S.isLevel.1 h.fixed (L := ⟨H.map K.G.subtype, K.K.isOpen.isOpenMap_subtype_val _ op⟩)
    (fun w hw g hg => ⟨⟨g, hg.2⟩, show One _ (P.x g) by rw [h.unr w hw g hg]; exact one_one, rfl⟩) u e
  exact hv i k

theorem alg_large (h : IsTuple S P) : ∀ᶠ e in atTop, IsAlg E K.G e P := by
  obtain ⟨e, H⟩ := h.alg
  filter_upwards [eventually_ge_atTop e] with f le w g hg
  obtain ⟨d, hd⟩ := pow_dvd_pow p le
  simp only [hd, pow_mul]
  refine ⟨fun hw => ?_, fun hw i => by rw [(H w g hg).2 hw i, one_pow]⟩
  have m : g ^ p ^ e ∈ K.G := pow_mem (Subgroup.mem_inf.1 hg).2 _
  clear hd
  induction d with
  | zero => simpa using x_one h.toIsRep
  | succ d ih => rw [pow_succ, h.mul _ (pow_mem m _) _ m, ih, one_orderMul, (H w g hg).1 hw]

theorem regauge {γ : Place p → 𝔾 p} (hγ : ∀ w, γ w ∈ K.G) (h : IsTuple S P) : IsTuple S { P with j := fun w => triangularAlgebraMul P.t (P.x (γ w)⁻¹) (P.j (γ w • w)) } := by
  have m (w) : (γ w)⁻¹ ∈ K.G := inv_mem (hγ w)
  have one (w) (hw : w ∈ pPlaces p) : One (maximalIdeal R) (triangularAlgebraMul P.t (P.x (γ w)⁻¹) (P.j (γ w • w))) :=
    (One.mul_iff (h.x_mem _ (m w))).2 (h.j_mem _ (by simpa))
  refine ⟨⟨h.t_mem, h.x_mem, one, h.mul, h.cont, h.unr, fun w hw g hg => ?_, h.tors⟩, h.finite, h.flat, h.field, h.f1, h.fixed, h.t_dvd, h.alg, h.spans⟩
  have m' := mul_mem (hγ (g • w)) (mul_mem hg (m w))
  obtain ⟨b, hb, e, -⟩ := h.flag (γ w • w) (by simpa) _ m'
  simp only [mul_smul, inv_smul_smul] at e
  replace e := congrArg (triangularAlgebraMul P.t (P.x (γ (g • w))⁻¹)) e
  rw [← orderMul_assoc, ← h.mul _ (m _) _ m', inv_mul_cancel_left, h.mul _ hg _ (m _), orderMul_assoc, ← orderMul_assoc _ _ _ b] at e
  have side : γ w • w ∈ E.P ↔ w ∈ E.P := (E.isPrimeSet_P (K := K.G) K.le).stable.smul_mem_iff (hγ w)
  rw [propext side] at hb
  refine ⟨b, hb, e, fun d i => ?_⟩
  obtain ⟨u, hu, eu, -⟩ := h.flag (γ w • w) (by simpa) _ (m w)
  obtain ⟨b', hb', e', δ⟩ := h.flag w hw g hg
  rw [propext side] at hu
  rw [inv_smul_smul] at eu
  rw [Place.mem_D.1 d] at e e'
  rw [eu, ← orderMul_assoc, e', orderMul_assoc, orderMul_assoc] at e
  have := congrFun₂ (One.cancel (h.j_mem w hw) e) i i
  rw [(triangularAlgebraMul_mem_triangular _ hb' hu).2, (triangularAlgebraMul_mem_triangular _ hu hb).2, mul_comm, δ d] at this
  have o : u i i - 1 ∈ maximalIdeal R := by simpa using (One.mul_iff (h.j_mem w hw)).1 (eu ▸ one w hw) i i
  exact (isUnit_of_mem_nonunits_one_sub_self _ (sub_mem_comm_iff.1 o)).mul_left_cancel this.symm

variable {O : I → Type} [∀ i, CommRing (O i)] [∀ i, IsCNL (O i)] [∀ i, Algebra ℤ_[p] (O i)] [Finite I] [Nonempty I]

structure IsOrder (π : ∀ i, R →ₐ[ℤ_[p]] O i) (c : ℕ) : Prop where
  loc : ∀ i r, π i r ∈ maximalIdeal _ ↔ r ∈ maximalIdeal R
  inj : ∀ {r s}, (∀ i, π i r = π i s) → r = s
  onto : ∀ x : ∀ i, O i, ∃ r, ∀ i, π i r = p ^ c * x i
  mem : (p : R) ∈ maximalIdeal R
  pow : ∀ i (e : ℕ), ∀ᶠ k : ℕ in atTop, ∀ x ∈ maximalIdeal (O i) ^ k, (p : O i) ^ e ∣ x

namespace IsOrder
variable {π : ∀ i, R →ₐ[ℤ_[p]] O i} (o : IsOrder π c)
include o
theorem mat (e : ∀ i, a.map (π i) = b.map (π i)) : a = b := Matrix.ext fun u v => o.inj fun i => congrFun₂ (e i) u v
theorem dvd {r s : R} (h : ∀ i, π i r * p ^ c ∣ π i s) : r ∣ s := by
  choose x hx using h
  obtain ⟨y, hy⟩ := o.onto x
  exact ⟨y, o.inj fun i => by rw [map_mul, hy, hx, mul_assoc]⟩

theorem spans {s : Set (Mat n R)} (h : ∀ i, ∃ e : ℕ, ∀ y : Mat n (O i), (p : O i) ^ e • y ∈ Submodule.span (O i) ((·.map (π i)) '' s)) :
    ∃ e : ℕ, ∀ y : Mat n R, (p : R) ^ e • y ∈ Submodule.span R s := by
  classical
  have := Fintype.ofFinite I
  choose e he using h
  obtain ⟨N, hN⟩ := Finite.exists_le e
  have key (i) (v : Mat n (O i)) (hv : v ∈ Submodule.span (O i) ((·.map (π i)) '' s)) :
      ∀ x : O i, ∃ u ∈ Submodule.span R s, ∀ k l, π i (u k l) = p ^ c * x * v k l ∧ ∀ j ≠ i, π j (u k l) = 0 := by
    refine Submodule.span_induction ?_ (fun _ => ⟨0, zero_mem _, by simp⟩) (fun v w _ _ a b x => ?_) (fun y v _ a x => ?_) hv
    · rintro _ ⟨v, hv, rfl⟩ x
      obtain ⟨r, hr⟩ := o.onto (Pi.single i x)
      exact ⟨r • v, Submodule.smul_mem _ _ (Submodule.subset_span hv), by simp +contextual [hr]⟩
    · obtain ⟨u, hu, a⟩ := a x
      obtain ⟨u', hu', b⟩ := b x
      exact ⟨u + u', add_mem hu hu', fun k l => ⟨by simp [(a k l).1, (b k l).1, mul_add], fun j ne => by simp [(a k l).2 j ne, (b k l).2 j ne]⟩⟩
    · simpa [mul_assoc] using a (x * y)
  refine ⟨c + N, fun y => ?_⟩
  choose u hu H using fun i => key i _ (he i (y.map (π i))) (p ^ (N - e i))
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hu i
  refine Matrix.ext fun k l => o.inj fun i => ?_
  rw [Matrix.sum_apply, map_sum, Fintype.sum_eq_single i fun j ne => (H j k l).2 i ne.symm, (H i k l).1, pow_add, ← pow_sub_mul_pow _ (hN i)]
  simp [mul_assoc]

theorem glue {Z : ∀ i, Rep p n (O i)} (h : ∀ i, IsTuple S (Z i)) {x : 𝔾 p → Mat n R} (ht : ∀ i, π i ∘ t = (Z i).t)
    (hx : ∀ g ∈ K.G, ∀ i, (x g).map (π i) = (Z i).x g) (hj : ∀ w ∈ pPlaces p, ∃ j : Mat n R, ∀ i, j.map (π i) = (Z i).j w) :
    ∃ j δ, IsTuple S ⟨t, x, j, δ⟩ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  choose! j hj using hj
  have mul (i) (a b : Mat n R) : (triangularAlgebraMul t a b).map (π i) = triangularAlgebraMul (Z i).t (a.map (π i)) (b.map (π i)) := ht i ▸ map_orderMul t (π i).toRingHom a b
  have one {a : Mat n R} {b} (e : a.map (π i₀) = b) (h : One (maximalIdeal _) b) : One (maximalIdeal _) a := fun i k =>
    (o.loc i₀ _).1 (by simpa [← e, Matrix.one_apply] using h i k)
  have jm (w) (hw : w ∈ pPlaces p) := one (hj w hw i₀) ((h i₀).j_mem w hw)
  have ex (w) (g : 𝔾 p) (hw : w ∈ pPlaces p) : ∃ b : Mat n R, triangularAlgebraMul t (x g) (j w) = triangularAlgebraMul t (j (g • w)) b :=
    ((jm (g • w) (by simpa)).unit t).dvd (a := Ot.of t (triangularAlgebraMul t (x g) (j w)))
  choose! b hb using ex
  have eb {w g i u} (hw : w ∈ pPlaces p) (hg : g ∈ K.G) (e : triangularAlgebraMul (Z i).t ((Z i).x g) ((Z i).j w) = triangularAlgebraMul (Z i).t ((Z i).j (g • w)) u) (k l) :
      π i (b w g k l) = u k l := by
    have hw' : g • w ∈ pPlaces p := by simpa
    have := congr($(hb w g hw).map (π i))
    rw [mul, mul, hx g hg, hj w hw, hj _ hw', e] at this
    rw [One.cancel ((h i).j_mem _ hw') this]; rfl
  have δ {w g} (hw : w ∈ pPlaces p) (hg : g ∈ w.D ⊓ K.G) (i k) : π i (b w g k k) = (Z i).δ w g k := by
    obtain ⟨u, -, e, d⟩ := (h i).flag w hw g hg.2
    rw [eb hw hg.2 e, d hg.1]
  refine ⟨j, fun w g k => b w g k k, ⟨fun k => (o.loc i₀ _).1 (by simpa [← ht] using (h i₀).t_mem k), fun g hg => one (hx g hg i₀) ((h i₀).x_mem g hg), jm,
    fun g hg k hk => o.mat fun i => ?_, fun k l => isCont_self_iff.2 fun m g => ?_, fun w hw g hg => o.mat fun i => ?_,
    fun w hw g hg => ⟨b w g, fun k l out => o.inj fun i => ?_, hb w g hw, fun _ _ => rfl⟩, fun w hw g hg f k => o.inj fun i => ?_⟩,
    ?_, ?_, (h i₀).field, (h i₀).f1, (h i₀).fixed, fun k => ?_, ?_, fun L => o.spans fun i => ?_⟩ <;> try dsimp only
  · rw [mul, hx _ hg, hx _ hk, hx _ (mul_mem hg hk), (h i).mul _ hg _ hk]
  · choose N hN using fun i => (o.pow i (m + c)).exists
    filter_upwards [eventually_all.2 fun i => isCont_self_iff.1 ((h i).cont k l) (N i) g] with g' H
    refine Ideal.mem_of_dvd _ (o.dvd fun i => ?_) (Ideal.pow_mem_pow o.mem m)
    simpa [← hx _ g.2, ← hx _ g'.2, pow_add] using hN i _ (H i)
  · simp [hx g hg.2, (h i).unr w hw g hg]
  · obtain ⟨u, hu, e, -⟩ := (h i).flag w hw g hg
    rw [eb hw hg e, hu k l out, map_zero]
  · rw [δ hw hg, (h i).tors w hw g hg f, map_one]
  · have := fun i => (h i).finite
    exact .of_injective (LinearMap.pi fun i => (π i).toLinearMap) fun _ _ e => o.inj (congrFun e)
  · exact mem_nonZeroDivisors_iff_right.2 fun r e => o.inj fun i => by
      rw [map_zero]; exact (h i).flat.2 _ (by simpa using congr(π i $e))
  · choose e he using fun i => (h i).t_dvd k
    obtain ⟨N, hN⟩ := Finite.exists_le e
    exact ⟨N + c, o.dvd fun i => by simpa [← ht, pow_add] using mul_dvd_mul_right ((he i).trans (pow_dvd_pow _ (hN i))) (p ^ c)⟩
  · obtain ⟨e, he⟩ := (eventually_all.2 fun i => alg_large (h i)).exists
    refine ⟨e, fun w g hg => ⟨fun hw => o.mat fun i => ?_, fun hw k => o.inj fun i => ?_⟩⟩
    · simp [hx _ (pow_mem (Subgroup.mem_inf.1 hg).2 _), (he i w g hg).1 hw]
    · rw [map_pow, map_mul, AlgHom.commutes, map_one]
      dsimp only
      rw [δ hw ⟨w.I_le_D hg.1, hg.2⟩]; exact (he i w g hg).2 hw k
  · rw [Set.image_image, Set.image_congr (g := (Z i).x)]
    exacts [(h i).spans L, fun g hg => hx g hg.1.1 i]
end IsOrder

end ArtinAllFields.EF.MC.CoreGluing
