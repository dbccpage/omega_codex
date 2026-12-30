import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RibbonRelationsTwist
open ArtinSoluble ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂

theorem frobSum_congr {G R : Type} [Group G] [CommRing R] {T : G → R} (N : Subgroup G) [N.Normal]
    (h : ∀ x, ∀ q ∈ N, T (x * q) = T x) {m : ℕ} {g g' : Fin m → G} (e : ∀ i, (g i)⁻¹ * g' i ∈ N) :
    frobSum T m g = frobSum T m g' := by
  let T' : G ⧸ N → R := fun x => T x.out
  have : T = T' ∘ QuotientGroup.mk' N := funext fun x => by
    obtain ⟨q, hq⟩ := QuotientGroup.mk_out_eq_mul N x
    simp [T', hq, h x q.1 q.2]
  rw [this, frobSum_comp, frobSum_comp]
  congr 1
  funext i
  exact QuotientGroup.eq.2 (e i)

theorem frobSum_mem {G R : Type} [Group G] [CommRing R] {T : G → R} {n m : ℕ} {I : Ideal R}
    (h : ∀ g, frobSum T n g ∈ I) (l : n ≤ m) (g : Fin m → G) : frobSum T m g ∈ I := by
  have k : frobSum (Ideal.Quotient.mk I ∘ T) n = 0 := funext fun g => by
    rw [← frobSum_map]; exact Ideal.Quotient.eq_zero_iff_mem.2 (h g)
  rw [← Ideal.Quotient.eq_zero_iff_mem, frobSum_map]
  exact congrFun (frobSum_mono k l) g

theorem sep {R Q ι : Type} [CommRing R] [CommRing Q] [IsDomain Q] [CharZero Q] (π : R →+* Q) (d : R →+ Q)
    (hd : ∀ r, π r = 0 → d r = 0) (P : R) (hP : π P ≠ 0) {lam : Q} (hl : lam ≠ 0) (s : Finset ι) (X : ι → R) (c : ι → ℤ)
    (h : ∀ i ∈ s, d (X i) * π P - π (X i) * d P = lam * c i * π P * π (X i)) (z : ∑ i ∈ s, π (X i) = 0)
    {i₀ : ι} (hi : i₀ ∈ s) (u : ∀ i ∈ s, c i = c i₀ → i = i₀) : π (X i₀) = 0 := by
  classical
  have step (e : ι → ℤ) (z : ∑ i ∈ s, (e i : Q) * π (X i) = 0) : ∑ i ∈ s, (e i : Q) * (c i : Q) * π (X i) = 0 := by
    have k : ∑ i ∈ s, (e i : Q) * d (X i) = 0 := by
      have := hd (∑ i ∈ s, e i • X i) (by simpa [map_sum, zsmul_eq_mul] using z)
      simp only [map_sum, map_zsmul] at this
      simpa [zsmul_eq_mul] using this
    have : lam * π P * ∑ i ∈ s, (e i : Q) * (c i : Q) * π (X i) = 0 := by
      calc lam * π P * ∑ i ∈ s, (e i : Q) * (c i : Q) * π (X i)
          = ∑ i ∈ s, ((e i : Q) * d (X i) * π P - (e i : Q) * π (X i) * d P) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi => by linear_combination -(e i : Q) * h i hi
        _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, k, z, zero_mul, zero_mul, sub_zero]
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hl hP)
  have all (L : Finset ℤ) : ∑ i ∈ s, ((∏ a ∈ L, (c i - a) : ℤ) : Q) * π (X i) = 0 := by
    induction L using Finset.induction with
    | empty => simpa using z
    | @insert a L ha ih =>
      have := step _ ih
      calc ∑ i ∈ s, ((∏ b ∈ insert a L, (c i - b) : ℤ) : Q) * π (X i)
          = ∑ i ∈ s, (((∏ b ∈ L, (c i - b) : ℤ) : Q) * (c i : Q) * π (X i) - (a : Q) * (((∏ b ∈ L, (c i - b) : ℤ) : Q) * π (X i))) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert ha, Int.cast_mul, Int.cast_sub]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, this, ← Finset.mul_sum, ih, mul_zero, sub_zero]
  have := all ((s.image c).erase (c i₀))
  rw [Finset.sum_eq_single i₀ (fun i hi ne => by
    rw [Finset.prod_eq_zero (i := c i) (Finset.mem_erase.2 ⟨fun e => ne (u i hi e), Finset.mem_image_of_mem c hi⟩) (sub_self _)]
    simp) (fun n => (n hi).elim)] at this
  refine (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a ha => ?_))
  exact sub_ne_zero.2 (Finset.mem_erase.1 ha).1.symm

theorem charZero_of_p {p : ℕ} [Fact p.Prime] (O : Type) {R : Type} [CommRing O] [IsScal p O] [CommRing R] [Algebra O R]
    [IsDomain R] (h : (p : R) ≠ 0) : CharZero R := by
  let f := (algebraMap O R).comp (padicIntHom p O)
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at hx
    exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ h) hx
  exact charZero_of_injective_ringHom inj

theorem jet_rel {R : Type} [CommRing R] {w Φ c α β : R} {I : ℕ → Ideal R} {J : Ideal R} {m : ℕ} (d : R →+ R)
    (mul : ∀ a b, d (a * b) = a * d b + b * d a) (one : I 1 = J)
    (cancel : ∀ r, w ^ m * r ∈ I (m + 1) → r ∈ I 1) (st : ∀ r ∈ I (m + 1), d r ∈ I (m + 1))
    (hw : d w = 0) (hΦ : d Φ = c * Φ) (hx : β * Φ - α * w ^ m ∈ I (m + 1)) :
    d β * α + c * β * α - β * d α ∈ J := by
  have d1 : d 1 = 0 := by simpa using mul 1 1
  have hwm : d (w ^ m) = 0 := by
    clear hx cancel st
    induction m with
    | zero => simpa using d1
    | succ l ih => rw [pow_succ, mul, hw, ih, mul_zero, mul_zero, add_zero]
  have h := st _ hx
  rw [map_sub, mul, mul, hΦ, hwm] at h
  have k := sub_mem (Ideal.mul_mem_left _ β h) (Ideal.mul_mem_left _ (d β + c * β) hx)
  rw [← one]
  refine cancel _ ?_
  convert k using 1
  ring

end ArtinAllFieldsProofs.RibbonRelationsTwist
