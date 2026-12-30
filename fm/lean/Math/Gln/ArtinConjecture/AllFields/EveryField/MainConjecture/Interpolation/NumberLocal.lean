import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Eigenvalues
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Matrix
open Gal (Mat toMat tri)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCNL O] [IsDomain O] [IsDiscreteValuationRing O]
variable {P : Rep p n O} {w : Place p} {g c : 𝔾 p}

def tm (P : Rep p n O) (g : 𝔾 p) : Mat n O := toMat P.t (P.x g)

theorem toMat_quot {I : Ideal O} {M : Mat n O} (h : ∀ i k, (M - 1) i k ∈ I) (t) : (toMat t M).map (Ideal.Quotient.mk I) = 1 := by
  rw [Gal.map_toMat, show M.map (Ideal.Quotient.mk I) = (Ideal.Quotient.mk I).mapMatrix 1 from Matrix.ext fun i k => Ideal.Quotient.eq.2 (h i k), _root_.map_one, Gal.toMat_one]

theorem toMat_unit {M : Mat n O} (h : ∀ i k, (M - 1) i k ∈ maximalIdeal O) (t) : IsUnit (toMat t M) :=
  (isUnit_iff_isUnit_det _).2 (.of_map (residue O) _ (by rw [RingHom.map_det, show (residue O).mapMatrix (toMat t M) = 1 from toMat_quot h t]; simp))

theorem tri_diag {up} {A B : Mat n O} (a : A ∈ tri n O up) (b : B ∈ tri n O up) (i) : (A * B) i i = A i i * B i i :=
  Fintype.sum_eq_single i fun k ne => mul_eq_zero.2 (Or.imp (a i k) (b k i) (by cases up <;> simp [Gal.Out, ne, ne.symm]))

theorem tri_char {up} {A : Mat n O} (a : A ∈ tri n O up) : A.charpoly = ∏ i, (.X - .C (A i i)) ∧ A.det = ∏ i, A i i := by
  have k (A : Mat n O) (h : A.BlockTriangular id) := And.intro (charpoly_of_upperTriangular A h) (det_of_upperTriangular h)
  cases up
  · simpa using k Aᵀ fun i k h => a k i h
  · exact k A fun i k h => a i k h

theorem char_conj {A B J : Mat n O} (u : IsUnit J) (h : A * J = J * B) : A.charpoly = B.charpoly := by
  obtain ⟨u, rfl⟩ := u
  rw [u.eq_mul_inv_iff_mul_eq.2 h, charpoly_mul_comm, Units.inv_mul_cancel_left]

variable (F) in
structure IsLoc (P : Rep p n O) (w : Place p) (χ : 𝔾 p → Fin (n + 1) → O) : Prop where
  mul : ∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, χ (g * h) = χ g * χ h
  roots : ∀ g ∈ w.D ⊓ F.G, (tm P g).charpoly = ∏ i, (.X - .C (χ g i))
  wild : w ∈ pPlaces p → χ = P.δ w

theorem root_near {I : Ideal O} (h : (tm P g).map (Ideal.Quotient.mk I) = 1) {α : Fin (n + 1) → O} (r : (tm P g).charpoly = ∏ i, (.X - .C (α i))) (i) : (α i - 1) ^ (n + 1) ∈ I := by
  have : (tm P g).charpoly.IsRoot (α i) := r ▸ (Polynomial.isRoot_prod ..).2 ⟨i, by simp⟩
  replace := this.map (f := Ideal.Quotient.mk I)
  rw [← charpoly_map, h, charpoly_one] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)

theorem exists_single {G : Type} [CommGroup G] (m : w ∈ S) (χ : ↥(w.D ⊓ F.G) →* G) (k : clKer _ .univ ≤ χ.ker) :
    ∃ d : S.H →* G, (∀ g : ↥(w.D ⊓ F.G), d (S.loc w g) = χ g) ∧ ∀ u g, F.prime w ≠ F.prime u → d (S.loc u g) = 1 := by
  let v : S.primes := ⟨_, S.prime_mem_primes.2 m⟩
  let ρ : ↥(w.D ⊓ F.G) →* v.1.H := .mk' (fun g => S.proj v (S.loc w g)) fun a b => by rw [← _root_.map_mul, ← S.loc_mul a.2 b.2]; rfl
  have hρ (g) : ρ g = cl _ _ (F.mover w * g.1 * (F.mover w)⁻¹) := S.proj_incl v _
  have su : Function.Surjective ρ := (ArtinSoluble.toCl_surjective _ _).forall.2 fun a =>
    have e : F.mover w * ((F.mover w)⁻¹ * a * F.mover w) * (F.mover w)⁻¹ = a := by group
    ⟨⟨(F.mover w)⁻¹ * a * F.mover w, Fld.Lev.mover_conj_mem.1 (by rw [e]; exact a.2)⟩, by rw [hρ, e, cl_coe]⟩
  obtain ⟨d, h⟩ : ∃ d : _ →* G, ∀ g, d (ρ g) = χ g := by
    refine ⟨ρ.liftOfSurjective su ⟨χ, fun g (z : ρ g = 1) => k ?_⟩, ρ.liftOfRightInverse_comp_apply _ _ _⟩
    have := (S.loc_eq_one_iff (a := g.1) m).1 ((congrArg (S.incl v) ((hρ g).symm.trans z)).trans (_root_.map_one _))
    rw [cl_coe] at this; exact (QuotientGroup.eq_one_iff _).1 this
  exact ⟨d.comp (S.proj v), h, fun u g ne => (congrArg d (S.proj_incl_of_ne (u := v) ne _)).trans d.map_one⟩

variable (h : IsRep E F.G S.set P)
include h

theorem pointMatrix_mul (a : g ∈ F.G) (b : c ∈ F.G) : tm P (g * c) = tm P g * tm P c := by rw [tm, h.mul g a c b, Gal.toMat_orderMul]; rfl
theorem isUnit_pointMatrix (a : g ∈ F.G) : IsUnit (tm P g) := toMat_unit (h.x_mem g a) _
theorem pointMatrix_one : tm P 1 = 1 := (isUnit_pointMatrix h (one_mem _)).mul_left_cancel (by rw [← pointMatrix_mul h (one_mem _) (one_mem _), mul_one, mul_one])

theorem flag (hw : w ∈ pPlaces p) (m : g ∈ F.G) : ∃ b ∈ tri n O (w ∈ E.P),
    tm P g * toMat P.t (P.j w) = toMat P.t (P.j (g • w)) * b ∧ (g ∈ w.D → b.diag = P.δ w g) := by
  obtain ⟨b, t, e, d⟩ := h.flag w hw g m
  refine ⟨toMat P.t b, fun i k o => mul_eq_zero_of_right _ (t i k o), by rw [tm, ← Gal.toMat_orderMul, e, Gal.toMat_orderMul], fun m => funext fun i => ?_⟩
  rw [diag_apply, Gal.toMat_apply, d m, Gal.wt, Finset.prod_eq_one fun _ _ => if_neg (by omega), one_mul]

theorem exists_cocycle : ∃ d : Place p → 𝔾 p → Fin (n + 1) → O, ∀ w ∈ pPlaces p, ∀ g ∈ F.G,
    (g ∈ w.D → P.δ w g = d w g) ∧ ∀ c ∈ F.G, d w (c * g) = d (g • w) c * d w g := by
  choose! b t e d using fun w hw g m => flag (w := w) (g := g) h hw m
  refine ⟨fun w g => (b w g).diag, fun w hw g m => ⟨fun k => (d w hw g m k).symm, fun c k => ?_⟩⟩
  have hw' := Place.smul_mem_pPlaces (g := g).2 hw
  have : b w (c * g) = b (g • w) c * b w g := (toMat_unit (h.j_mem ((c * g) • w) (by simpa)) P.t).mul_left_cancel (by
    rw [← e w hw _ (mul_mem k m), pointMatrix_mul h k m, mul_assoc, e w hw g m, ← mul_assoc, e _ hw' c k, SemigroupAction.mul_smul, mul_assoc])
  have s : g • w ∈ E.P ↔ w ∈ E.P := (E.isPrimeSet_P F.le).stable.smul_mem_iff m
  simp only [this]
  exact funext (tri_diag (by simpa only [s] using t _ hw' c k) (t w hw g m))

theorem isLoc_wild (hw : w ∈ pPlaces p) : Interpolation₂.IsLoc F P w (P.δ w) where
  wild _ := rfl
  mul a ha b hb := by
    obtain ⟨d, k⟩ := exists_cocycle h
    rw [(k w hw _ (mul_mem ha hb).2).1 (mul_mem ha hb).1, (k w hw b hb.2).2 a ha.2, Place.mem_D.1 hb.1, (k w hw a ha.2).1 ha.1, (k w hw b hb.2).1 hb.1]
  roots g m := by
    obtain ⟨b, t, e, d⟩ := flag h hw m.2
    rw [Place.mem_D.1 m.1] at e
    rw [char_conj (toMat_unit (h.j_mem w hw) _) e, ← d m.1]; exact (tri_char t).1

theorem δ_conj (hw : w ∈ pPlaces p) (m : g ∈ w.D) (a : g ∈ F.G) (b : c ∈ F.G) : P.δ (c • w) (c * g * c⁻¹) = P.δ w g := by
  obtain ⟨d, k⟩ := exists_cocycle h
  have k' := k (c • w) (by simpa)
  have x := mul_mem a (inv_mem b)
  rw [(k' _ (mul_mem (mul_mem b a) (inv_mem b))).1 (by simpa), mul_assoc, (k' _ x).2 c b, smul_smul, inv_mul_cancel_right, Place.mem_D.1 m, mul_comm,
    ← (k w hw c b).2 _ x, inv_mul_cancel_right, (k w hw g a).1 m]

theorem numbers_small {δ : _ → S.H →* Oˣ} (nb : MC.Numbers δ P) (i a) : (δ i a).1 - 1 ∈ maximalIdeal O :=
  Ideal.Quotient.eq.1 <| congrArg Units.val <| DFunLike.congr_fun (S.hom_ext (f := (Units.map (residue O).toMonoidHom).comp (δ i)) (f' := 1) fun w m g k =>
    Units.ext (Ideal.Quotient.eq.2 (Ideal.IsPrime.mem_of_pow_mem inferInstance _ (root_near (toMat_quot (h.x_mem g k.2) _) (nb.roots w m g k) i)))) a

variable [PComplete p O]

theorem exists_local (m : w ∈ S) {χ} (l : Interpolation₂.IsLoc F P w χ) (i) :
    ∃ d : S.H →* Oˣ, (∀ g ∈ w.D ⊓ F.G, d (S.loc w g) = χ g i) ∧ ∀ u g, F.prime w ≠ F.prime u → d (S.loc u g) = 1 := by
  have sm (g : ↥(w.D ⊓ F.G)) : χ g i - 1 ∈ maximalIdeal O := Ideal.IsPrime.mem_of_pow_mem inferInstance _ (root_near (toMat_quot (h.x_mem g g.2.2) _) (l.roots g g.2) i)
  let ψ : ↥(w.D ⊓ F.G) →* Oˣ := .mk' (fun g => (isUnit_of_mem_nonunits_one_sub_self (χ g i) (sub_mem_comm_iff.1 (sm g))).unit)
    fun a b => Units.ext (congrFun (l.mul a a.2 b b.2) i)
  refine (exists_single m ψ fun g k => ?_).imp fun d k => ⟨fun g m => congrArg Units.val (k.1 ⟨g, m⟩), k.2⟩
  refine Units.ext (sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le (Ideal.mem_iInf.2 fun e => ?_)))
  let q := (Units.map (Ideal.Quotient.mk (maximalIdeal O ^ e)).toMonoidHom).comp ψ
  have hq {g} : g ∈ q.ker ↔ (ψ g).1 - 1 ∈ maximalIdeal O ^ e := Units.ext_iff.trans Ideal.Quotient.eq
  refine hq.1 (Subgroup.mem_sInf.1 k _ ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, Abelianization.commutator_subset_ker q, ⟨e, fun g => hq.2 ?_⟩, by simp⟩)
  · have c : ∀ᶠ g : F.G in nhds 1, ∀ i k, P.x g i k - P.x 1 i k ∈ maximalIdeal O ^ (e * (n + 1)) := eventually_all.2 fun i => eventually_all.2 fun k => by
      obtain ⟨N, -, -, c⟩ := h.cont i k
      rw [← ringJacobson_eq_maximalIdeal]; exact (c _ 1).mono fun _ m => (Ideal.mul_le_inf m).1
    have t : Continuous fun g : ↥(w.D ⊓ F.G) => (⟨g, g.2.2⟩ : F.G) := by fun_prop
    filter_upwards [(t.tendsto 1).eventually c] with g c
    have := root_near (I := maximalIdeal O ^ (e * (n + 1))) (by
      rw [← (Ideal.Quotient.mk _).mapMatrix.map_one, ← pointMatrix_one h, RingHom.mapMatrix_apply, tm, tm, Gal.map_toMat, Gal.map_toMat]
      exact congrArg _ (Matrix.ext fun i k => Ideal.Quotient.eq.2 (c i k))) (l.roots g g.2) i
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    apply hq.2
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this ⊢
    rwa [pow_mul, IsIntegrallyClosed.pow_dvd_pow_iff n.succ_ne_zero] at this
  · have := SModEq.sub_mem.1 ((SModEq.sub_mem.2 (sm g)).pow_pow_add_one (PComplete.mem_maximalIdeal p O) e)
    rw [one_pow] at this
    rw [_root_.map_pow]; exact Ideal.pow_le_pow_right e.le_succ this

theorem exists_of_loc {J : Type} [Fintype J] {w : J → Place p} (m : ∀ j, w j ∈ S) (inj : Function.Injective fun j => F.prime (w j))
    (su : ∀ u ∈ S, ∃ j, F.prime u = F.prime (w j)) {χ : J → _} (l : ∀ j, Interpolation₂.IsLoc F P (w j) (χ j)) :
    ∃ δ : _ → S.H →* Oˣ, MC.Numbers δ P ∧ ∀ j, ∀ g ∈ (w j).D ⊓ F.G, ∀ i, δ i (S.loc (w j) g) = χ j g i := by
  obtain ⟨δ, e⟩ : ∃ δ : _ → S.H →* Oˣ, ∀ j, ∀ g ∈ (w j).D ⊓ F.G, ∀ i, δ i (S.loc (w j) g) = χ j g i := by
    choose d a b using fun j => exists_local h (m j) (l j)
    exact ⟨fun i => ∏ j, d j i, fun j g m i => by rw [MonoidHom.finset_prod_apply, Fintype.prod_eq_single j fun k n => b k i _ _ (inj.ne n), a j i g m]⟩
  suffices k : ∀ u ∈ S, ∀ g ∈ u.D ⊓ F.G, (u ∈ pPlaces p → ∀ i, δ i (S.loc u g) = P.δ u g i) ∧ (tm P g).charpoly = ∏ i, (.X - .C (δ i (S.loc u g)).1) from
    ⟨δ, ⟨fun u a g b => (k u (S.isLevel.2 a) g b).1 a, fun u a g b => (k u a g b).2⟩, e⟩
  intro u hu g hg
  obtain ⟨j, eq⟩ := su u hu
  obtain ⟨c, hc, rfl⟩ := F.prime_eq_iff.1 eq
  obtain ⟨g, rfl⟩ : ∃ a, c * a * c⁻¹ = g := (MulAut.conj c).surjective g
  have a : g ∈ (w j).D := Place.conj_mem_D_smul.1 hg.1
  have b : g ∈ F.G := (F.G.mul_mem_cancel_left hc).1 ((F.G.mul_mem_cancel_right (inv_mem hc)).1 hg.2)
  simp only [S.loc_smul hc, e j g ⟨a, b⟩, Place.smul_mem_pPlaces]
  exact ⟨fun k i => by rw [δ_conj h k a b hc, (l j).wild k],
    (char_conj (isUnit_pointMatrix h hc) (by rw [← pointMatrix_mul h hg.2 hc, ← pointMatrix_mul h hc b, inv_mul_cancel_right])).trans ((l j).roots g ⟨a, b⟩)⟩

end ArtinAllFields.EF.MC.Interpolation₂
