import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Gluing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinAllFields.EF.MC.CoreGluing
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {n c : ℕ} {A R I : Type} [CommRing A] [IsCNL A] [Algebra ℤ_[p] A]
  [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {Q : K.Lev} {P : Rep p n A}

theorem all_of_seq {α : Type} [Nonempty α] {P Q : ℕ → α → Prop} (h : ∀ s : ℕ → α, (∀ᶠ m in NatHyperfilter, Q m (s m)) → ∀ᶠ m in NatHyperfilter, P m (s m)) :
    ∀ᶠ m in NatHyperfilter, ∀ a, Q m a → P m a :=
  (Ultrafilter.eventually_imp.2 (h fun m => Classical.epsilon fun a => ¬ (Q m a → P m a))).mono fun m H a =>
    by_contra fun k => Classical.epsilon_spec (p := fun a => ¬ (Q m a → P m a)) ⟨a, k⟩ H

theorem stages_le (hK : IsFixedField K.G) {S T} (a : Stages Q S) (b : Stages Q T) : ∀ᶠ m in NatHyperfilter, ∀ w ∈ S m, w.IsFixed → w ∈ T m := by
  have : Nonempty QPlace := (Place.IsFixed.exists_qPlace (w := E.v) ⟨p, E.v_mem⟩).nonempty
  filter_upwards [all_of_seq (Q := fun m v => Place.ofQ p v ∈ S m) (P := fun m v => Place.ofQ p v ∈ T m) fun v h => (b.set v).1 ((a.set v).2 h)]
    with m H w hw f
  obtain ⟨v, -, ⟨g, e, rfl⟩, -⟩ := f.exists_qPlace
  exact (T m).isLevel.stable _ (hK g e) _ (H v (((S m).isLevel.stable.smul_mem_iff (hK g e)).1 hw))

theorem chevalley_fin {ι : Type} (J : ι → Ideal A) (h : ∀ r, (∀ i, r ∈ J i) → r = 0) (e : ℕ) :
    ∃ s : Finset ι, ∀ r, (∀ i : s, r ∈ J i) → r ∈ maximalIdeal A ^ e := by
  classical
  obtain ⟨s, hs⟩ := chevalley (fun s : Finset ι => s.inf J) (Antitone.directed_ge fun _ _ => Finset.inf_mono)
    (eq_bot_iff.2 fun r hr => h r fun i => by simpa using Ideal.mem_iInf.1 hr {i}) e
  exact ⟨s, fun r hr => hs (Submodule.mem_finsetInf.2 fun i hi => hr ⟨i, hi⟩)⟩

theorem map_mem_pow (f : A →+* R) [IsLocalHom f] {e : ℕ} {a} (h : a ∈ maximalIdeal A ^ e) : f a ∈ maximalIdeal R ^ e :=
  Iwasawa.pow_le_comap (Ideal.map_le_iff_le_comap.2 fun a => map_nonunit f a) e h

variable (Q P) in
structure Cls where
  O : Type
  [ring : CommRing O] [dom : IsDomain O] [dvr : IsDiscreteValuationRing O] [cnl : IsCNL O] [alg : Algebra ℤ_[p] O]
  z : A →ₐ[ℤ_[p]] O
  [loc : IsLocalHom z]
  Q' : ℕ → K.Lev
  Z : ℕ → Rep p n O
  ap : IsApprox Q (P.map z) Q' Z
namespace Cls
attribute [instance] ring dom dvr cnl alg loc
variable (y : Cls Q P)
instance : Module.Finite ℤ_[p] y.O := y.ap.tuple.exists.choose_spec.finite
theorem p_mem : (p : y.O) ∈ maximalIdeal _ := by
  rw [← map_natCast (algebraMap ℤ_[p] y.O), ← Ideal.mem_comap, eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) _)]
  exact PadicInt.p_nonunit
theorem mem_pow {x : y.O} {e} (h : (p : y.O) ^ c ∣ x) (l : e ≤ c) : x ∈ maximalIdeal y.O ^ e :=
  Ideal.mem_of_dvd _ ((pow_dvd_pow _ l).trans h) (Ideal.pow_mem_pow y.p_mem e)
theorem pow (e : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ x ∈ maximalIdeal y.O ^ k, (p : y.O) ^ e ∣ x := by
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_eq_of_principal y.O (IsPrincipalIdealRing.principal _) (.span {(p : y.O) ^ e})
    (by simp [nonZeroDivisors.ne_zero y.ap.tuple.exists.choose_spec.flat])
  filter_upwards [eventually_ge_atTop k] with l le x hx
  exact Ideal.mem_span_singleton.1 (hk ▸ Ideal.pow_le_pow_right le hx)
theorem near (c : ℕ) {s} (hs : ofSeq p s ∈ K.G) : ∀ᶠ m in NatHyperfilter, ∀ k l, (p : y.O) ^ c ∣ (y.Z m).x (ofAbsGaloisRat p (s m)) k l - y.z (P.x (ofSeq p s) k l) :=
  let ⟨e, h⟩ := (y.pow c).exists; (y.ap.x s hs e).mono fun _ H k l => h _ (H k l)
theorem near_j (c : ℕ) {w} (hw : w ∈ pPlaces p) (s : w ∈ Set.range (Place.ofQ p)) : ∀ᶠ m in NatHyperfilter, ∀ k l, (p : y.O) ^ c ∣ (y.Z m).j w k l - y.z (P.j w k l) :=
  let ⟨e, h⟩ := (y.pow c).exists; (y.ap.j w hw s e).mono fun _ H k l => h _ (H k l)
end Cls

variable [Finite I] [Nonempty I] (y : I → Cls Q P)
def Near (c : ℕ) (x : ∀ i, (y i).O) (a : A) : Prop := ∀ i, (p : (y i).O) ^ c ∣ x i - (y i).z a
section
variable {y} {x x' : ∀ i, (y i).O} {a a' : A}
theorem Near.add (h : Near y c x a) (k : Near y c x' a') : Near y c (x + x') (a + a') := fun i => by
  simpa [add_sub_add_comm] using (h i).add (k i)
theorem Near.mul (h : Near y c x a) (k : Near y c x' a') : Near y c (x * x') (a * a') := fun i => by
  simpa using dvd_mul_sub_mul (h i) (k i)
theorem Near.unit (h : Near y c x a) (pos : 1 ≤ c) (i) : IsUnit (x i) ↔ IsUnit a := by
  rw [← isUnit_map_iff (y i).z a, ← residue_ne_zero_iff_isUnit, ← residue_ne_zero_iff_isUnit,
    show residue _ (x i) = residue _ ((y i).z a) from Ideal.Quotient.eq.2 (by simpa only [pow_one] using (y i).mem_pow (h i) pos)]
end

structure IsNear (π : ∀ i, R →ₐ[ℤ_[p]] (y i).O) (c : ℕ) : Prop extends IsOrder π c where
  near : ∀ r, ∃ a, Near y c (π · r) a
  lift : ∀ x a, Near y c x a → ∃ r, ∀ i, π i r = x i

theorem exists_near (pos : 1 ≤ c) : ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : Algebra ℤ_[p] R) (π : ∀ i, R →ₐ[ℤ_[p]] (y i).O), IsNear y π c := by
  obtain ⟨R, _, _, f, inj, near, lift⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (f : R →ₐ[ℤ_[p]] ∀ i, (y i).O), Function.Injective f ∧
      (∀ r, ∃ a, Near y c (f r) a) ∧ ∀ x a, Near y c x a → ∃ r, ∀ i, f r i = x i :=
    let R : Subalgebra ℤ_[p] (∀ i, (y i).O) :=
      { carrier := {x | ∃ a, Near y c x a}, add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩, mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
        algebraMap_mem' := fun a => ⟨algebraMap _ _ a, by simp [Near]⟩ }
    ⟨R, _, _, R.val, Subtype.val_injective, fun r => r.2, fun x a h => ⟨⟨x, a, h⟩, fun _ => rfl⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let π (i) := (Pi.evalAlgHom ℤ_[p] (fun i => (y i).O) i).comp f
  have := (π i₀).toRingHom.domain_nontrivial
  have fin : f.toRingHom.Finite := .of_comp_finite (f := algebraMap ℤ_[p] R) (by
    rw [AlgHom.toRingHom_eq_coe, f.comp_algebraMap, RingHom.finite_algebraMap]; infer_instance)
  have unit {r a} (h : Near y c (f r) a) (u : IsUnit a) : IsUnit r :=
    (fin.to_isIntegral.isLocalHom inj).1 r (Pi.isUnit_iff.2 fun i => (h.unit pos i).2 u)
  have : IsLocalRing R := .of_isUnit_or_isUnit_one_sub_self fun r =>
    let ⟨a, h⟩ := near r; (isUnit_or_isUnit_one_sub_self a).imp (unit h) (unit fun i => by simpa using dvd_sub_comm.1 (h i))
  have : IsCNL R := isCNL_of_finite_of_isLocalRing (algebraMap ℤ_[p] R) (RingHom.finite_algebraMap.2 (.of_injective f.toLinearMap inj))
  have loc (i r) : π i r ∈ maximalIdeal _ ↔ r ∈ maximalIdeal R :=
    let ⟨a, h⟩ := near r; not_congr ⟨fun u => unit h ((h.unit pos i).1 u), .map _⟩
  exact ⟨R, _, this, _, π, ⟨loc, fun e => inj (funext e), fun x => lift _ 0 (by simp [Near]), (loc i₀ _).1 (by rw [map_natCast]; exact Cls.p_mem _),
    fun i => (y i).pow⟩, near, lift⟩

namespace IsNear
variable {y} {π : ∀ i, R →ₐ[ℤ_[p]] (y i).O} (o : IsNear y π c)
def ideal (𝔞 : Ideal A) : Ideal R where
  carrier := {r | ∃ a ∈ 𝔞, Near y c (π · r) a}
  zero_mem' := ⟨0, zero_mem _, by simp [Near]⟩
  add_mem' := fun ⟨_, m, a⟩ ⟨_, m', b⟩ => ⟨_, add_mem m m', by simpa [Near] using a.add b⟩
  smul_mem' := fun r _ ⟨_, m, b⟩ => let ⟨x, a⟩ := o.near r; ⟨_, 𝔞.mul_mem_left x m, by simpa [Near] using a.mul b⟩

include o
theorem tuple (i₀) : ∀ᶠ m in NatHyperfilter, ∃ T : Rep p n R, IsTuple ((y i₀).Q' m) T ∧ (∀ i, π i ∘ T.t = ((y i).Z m).t) ∧
    ∀ g ∈ K.G, ∀ i, (T.x g).map (π i) = ((y i).Z m).x g := by
  have hK := (y i₀).ap.tuple.exists.choose_spec.field
  have lift {x : ∀ i, Mat n (y i).O} {a : Mat n A} (h : ∀ i k l, (p : (y i).O) ^ c ∣ x i k l - (y i).z (a k l)) : ∃ r : Mat n R, ∀ i, r.map (π i) = x i := by
    choose r hr using fun k l => o.lift (x · k l) (a k l) (h · k l)
    exact ⟨.of r, fun i => Matrix.ext fun k l => hr k l i⟩
  choose t ht using fun k => o.lift (fun i => (y i).z (P.t k)) (P.t k) (by simp [Near])
  have hx : ∀ᶠ m in NatHyperfilter, ∀ g, ofAbsGaloisRat p g ∈ K.G → ∃ r : Mat n R, ∀ i, r.map (π i) = ((y i).Z m).x (ofAbsGaloisRat p g) := all_of_seq fun s hs =>
    (eventually_all.2 fun i => (y i).near c ((DeterminantLimit.ofSeq_mem hK).2 hs)).mono fun m => lift
  have ex (w) (hw : w ∈ pPlaces p) : ∃ u : K.G, u.1 • w ∈ Set.range (Place.ofQ p) := by
    obtain ⟨v, -, ⟨u, e, rfl⟩, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
    exact ⟨⟨u, hK u e⟩⁻¹, by simp⟩
  choose! u hu using ex
  have hγ (w) : (u (K.prime w).place).1 * K.mover w ∈ K.G := mul_mem (u _).2 (K.mover_mem w)
  have hj : ∀ᶠ m in NatHyperfilter, ∀ v ∈ (wildLev K).primes, ∃ r : Mat n R, ∀ i, r.map (π i) = ((y i).Z m).j ((u v.place).1 • v.place) :=
    (eventually_all_finset _).2 fun v hv => have hv := (wildLev K).mem_primes.1 hv
      (eventually_all.2 fun i => (y i).near_j c (Place.smul_mem_pPlaces.2 hv) (hu _ hv)).mono fun m => lift
  filter_upwards [hx, hj, eventually_all.2 fun i => (y i).ap.tuple, eventually_all.2 fun i => stages_le hK (y i).ap.stages (y i₀).ap.stages]
    with m hx hj h le
  have ht' (i) : π i ∘ t = ((y i).Z m).t := by rw [(y i).ap.t]; exact funext (ht · i)
  have hx' (g) (hg : g ∈ K.G) : ∃ r : Mat n R, ∀ i, r.map (π i) = ((y i).Z m).x g :=
    (hx _ ((FixedSeq.ofAbsGaloisRat_mem hK).2 hg)).imp fun r e i => (e i).trans (x_congr (h i) hg (toAbsGaloisRat_ofAbsGaloisRat _))
  choose! x hx' using hx'
  have h' (i) : IsTuple ((y i₀).Q' m) ((y i).Z m) :=
    { h i with fixed := (h i₀).fixed, unr := fun w hw => (h i).unr w fun k => hw (le i w k ((h i).fixed w k)) }
  obtain ⟨j, δ, H⟩ := o.glue (fun i => regauge hγ (h' i)) ht' hx' fun w hw => by
    obtain ⟨j, e⟩ := hj (K.prime w) (by rw [Fld.Lev.mem_primes, ← K.mover_smul]; exact Place.smul_mem_pPlaces.2 hw)
    refine ⟨triangularAlgebraMul t (x ((u (K.prime w).place).1 * K.mover w)⁻¹) j, fun i => ?_⟩
    dsimp only
    rw [mul_smul, K.mover_smul, ← e, ← ht', ← hx' _ (inv_mem (hγ w))]
    exact map_orderMul t (π i).toRingHom _ _
  exact ⟨_, H, ht', hx'⟩

theorem thin {𝔞} (th : Thin P 𝔞 K) : ∀ᶠ m in NatHyperfilter, ∀ (T : Rep p n R) N, IsRep E K.G N T →
    (∀ g ∈ K.G, ∀ i, (T.x g).map (π i) = ((y i).Z m).x g) → Thin T (o.ideal 𝔞) K := by
  have hK := (y (Classical.arbitrary I)).ap.tuple.exists.choose_spec.field
  have key (w) (hw : w ∈ pPlaces p) : ∀ᶠ m in NatHyperfilter, ∃ g u : K.G, ↑g ∈ (u.1 • w).D ∧ K.σ g ≠ 0 ∧ P.IsOneMod 𝔞 g ∧
      ∀ k l, Near y c (fun i => ((y i).Z m).x g k l) (P.x g k l) := by
    obtain ⟨v, -, ⟨u, e, rfl⟩, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
    obtain ⟨g, d, σ, dies⟩ := th _ (Place.smul_mem_pPlaces.1 hw)
    have b := (Place.bijOn_ofQ (p := p) v).1
    have e' : ofAbsGaloisRat p (toAbsoluteGalois p g) = g := b.injOn (Place.ofAbsGaloisRat_mem_D_ofQ.2 (b.mapsTo d)) d (toAbsGaloisRat_ofAbsGaloisRat _)
    filter_upwards [eventually_all.2 fun i => (y i).near c (s := fun _ => toAbsoluteGalois p g) ((FixedSeq.ofAbsGaloisRat_mem hK).2 g.2)] with m H
    exact ⟨g, ⟨u, hK u e⟩⁻¹, by simpa using d, σ, dies, fun k l i => by rw [← e']; exact H i k l⟩
  filter_upwards [(eventually_all_finset (wildLev K).primes).2 fun v hv => key _ ((wildLev K).mem_primes.1 hv)] with m H T N h hx w hw
  obtain ⟨g, u, d, σ, dies, near⟩ := H (K.prime w) (by rw [Fld.Lev.mem_primes, ← K.mover_smul]; exact Place.smul_mem_pPlaces.2 hw)
  obtain ⟨u, d⟩ : ∃ u : K.G, ↑g ∈ (u.1 • w).D := ⟨u * ⟨_, K.mover_mem w⟩, by rwa [← K.mover_smul, ← mul_smul] at d⟩
  refine ⟨u⁻¹ * g * u, Place.mem_D_smul.1 d, ?_, vanishes_conj (𝔞 := o.ideal 𝔞) (g := g) h (fun k l => ⟨_, dies k l, fun i => ?_⟩) u⟩
  · rwa [Fld.σ, Fld.dε, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  · simpa [← hx _ g.2, Matrix.one_apply] using near k l i
end IsNear

theorem exists_tuples (fam : IsFamily Q P) (z : Cls Q P) (e : ℕ) : ∃ (R J : Type) (_ : CommRing R) (_ : IsCNL R) (_ : Algebra ℤ_[p] R) (_ : Finite J)
    (π : R →+* z.O) (𝔞 : J → Ideal R), IsLocalHom π ∧ IsReduced R ∧ (∀ r : R, ∃ a : ℤ, r - a ∈ maximalIdeal R) ∧ (∀ k, 𝔞 k ≠ ⊤) ∧
      (∃ f : ℕ, ∀ k, maximalIdeal R ^ f ≤ 𝔞 k) ∧ (∀ r, (∀ k, r ∈ 𝔞 k) → π r ∈ maximalIdeal z.O ^ e) ∧
      ∀ᶠ m in NatHyperfilter, ∃ T : Rep p n R, IsTuple (z.Q' m) T ∧ (∀ k, Thin T (𝔞 k) K) ∧ π ∘ T.t = (z.Z m).t ∧ ∀ g ∈ K.G, (T.x g).map π = (z.Z m).x g := by
  obtain ⟨J, _, 𝔞, N, h𝔞, small⟩ : ∃ (J : Type) (_ : Finite J) (𝔞 : J → Ideal A) (N : J → ℕ),
      (∀ k, 𝔞 k ≠ ⊤ ∧ maximalIdeal A ^ N k ≤ 𝔞 k ∧ Thin P (𝔞 k) K) ∧ ∀ a, (∀ k, a ∈ 𝔞 k) → a ∈ maximalIdeal A ^ e := by
    obtain ⟨s, hs⟩ := chevalley_fin (fun x : {x : Ideal A × ℕ // x.1 ≠ ⊤ ∧ maximalIdeal A ^ x.2 ≤ x.1 ∧ Thin P x.1 K} => x.1.1)
      (fun r h => fam.thin r fun 𝔞 e l t => (eq_or_ne 𝔞 ⊤).elim (· ▸ trivial) fun ne => h ⟨(𝔞, e), ne, l, t⟩) e
    exact ⟨s, inferInstance, _, _, fun k => k.1.2, hs⟩
  obtain ⟨M, hM⟩ := Finite.exists_le N
  obtain ⟨I, _, y, i₀, d, rfl, sep⟩ : ∃ (I : Type) (_ : Finite I) (y : I → Cls Q P) (i₀ : I) (d : I → ℕ), y i₀ = z ∧
      ∀ a, (∀ i, (y i).z a ∈ maximalIdeal _ ^ d i) → a ∈ maximalIdeal A ^ M := by
    have ex (r : {r : A // r ≠ 0}) : ∃ y : Cls Q P, y.z r ≠ 0 := by
      obtain ⟨O, _, _, _, _, _, z, _, ne, Q', Z, ap⟩ := fam.dense r r.2
      exact ⟨⟨O, z, Q', _, ap⟩, ne⟩
    choose y hy using ex
    obtain ⟨s, hs⟩ := chevalley_fin (fun x : _ × ℕ => (maximalIdeal _ ^ x.2).comap (y x.1).z) (fun r h => by_contra fun ne => hy ⟨r, ne⟩ <|
      (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top).le (Ideal.mem_iInf.2 fun m => h (⟨r, ne⟩, m))) M
    exact ⟨Option s, inferInstance, (·.elim z (y ·.1.1)), none, (·.elim 0 (·.1.2)), rfl, fun a h => hs a fun i => h (some i)⟩
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨c, pos, ec, dc⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop e).and (eventually_all.2 fun i => eventually_ge_atTop (d i)))).exists
  obtain ⟨R, _, _, _, π, o⟩ := exists_near y pos
  have mem {r a k} (h : Near y c (π · r) a) : r ∈ o.ideal (𝔞 k) → a ∈ 𝔞 k := fun ⟨b, hb, h'⟩ =>
    (Submodule.sub_mem_iff_left _ hb).1 <| (h𝔞 k).2.1 <| Ideal.pow_le_pow_right (hM k) <| sep _ fun i =>
      (y i).mem_pow (by simpa using (h' i).sub (h i)) (dc i)
  have loc (i) : IsLocalHom (π i).toRingHom := ⟨fun r => (not_iff_not.1 (o.loc i r)).1⟩
  refine ⟨R, J, _, ‹_›, ‹Algebra ℤ_[p] R›, ‹_›, (π i₀).toRingHom, fun k => o.ideal (𝔞 k), loc i₀, ⟨fun r h => o.inj fun i => by rw [(h.map (π i)).eq_zero, map_zero]⟩,
    fun r => ?_, fun k t => (h𝔞 k).1 ((Ideal.eq_top_iff_one _).2 (mem (r := 1) (by simp [Near]) ((Ideal.eq_top_iff_one _).1 t))), ?_, fun r hr => ?_, ?_⟩
  · obtain ⟨a, h⟩ := o.near r
    exact (fam.res a).imp fun b m u => m ((Near.unit (y := y) (x := (π · (r - b))) (fun i => by simpa using h i) pos i₀).1 (u.map _))
  · obtain ⟨f, hf⟩ := (eventually_all.2 fun i => (y i).pow c).exists
    exact ⟨f, fun k r hr => ⟨0, zero_mem _, fun i => by simpa using hf i _ (map_mem_pow (π i).toRingHom hr)⟩⟩
  · obtain ⟨a, h⟩ := o.near r
    exact (Submodule.sub_mem_iff_left _ (map_mem_pow ((y i₀).z : A →+* (y i₀).O) (small a fun k => mem h (hr k)))).1 ((y i₀).mem_pow (h i₀) ec)
  · filter_upwards [o.tuple i₀, eventually_all.2 fun k => o.thin (h𝔞 k).2.2] with m ⟨T, h, ht, hx⟩ th
    exact ⟨T, h, fun k => th k T _ h.toIsRep hx, ht i₀, fun g hg => hx g hg i₀⟩

end ArtinAllFields.EF.MC.CoreGluing
