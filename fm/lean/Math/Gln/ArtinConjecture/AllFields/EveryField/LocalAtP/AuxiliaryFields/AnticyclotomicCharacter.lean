import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.AnticyclotomicRank
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.AnticyclotomicCombinations
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.AnticyclotomicFrobenius
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.AnticyclotomicNonvanishing
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.LocalWitnesses
import Gln.ArtinConjecture.AllFields.EveryField.BaseField
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_isReps_sum_locDeg_eq_relIndex (D : Setting p) (t) : ∃ (n : ℕ) (v : Fin n → Place p), IsReps D.F (D.wildPlacesOfSign t) v ∧ ∑ i, (v i).locDeg D.k = D.F.toSubgroup.relIndex D.sgn.ker := by
  obtain ⟨g, rfl⟩ := D.sgn_onto t
  have l : D.F.toSubgroup ≤ D.sgn.ker := D.sgn_F
  have e : (D.B.place g).prime D.sgn.ker = D.wildPlacesOfSign (D.sgn g) := by
    ext w; constructor
    · rintro ⟨x, m : _ = _, rfl⟩
      exact ⟨g * x⁻¹, by simpa using m, by simp [D.B.place_mul]⟩
    · rintro ⟨x, m : _ = _, rfl⟩
      exact ⟨(g⁻¹ * x)⁻¹, by simp [m], by rw [← D.B.place_mul, mul_inv_cancel_left]⟩
  obtain ⟨n, v, r⟩ := (((D.B.place g).isPrimeSet_prime _).mono l).exists_reps
  refine ⟨n, v, e ▸ r, .trans (Finset.sum_congr rfl fun i _ => ?_) (r.sum_relIndex l)⟩
  obtain ⟨x, -, q⟩ := e.le (r.mem i)
  rw [← q, ← D.B.finrank_fld, D.fld_eq D.L_le_k D.k_le_F, D.B.finrank_fld]
  refine congrArg D.F.toSubgroup.relIndex (left_eq_inf.2 fun y m => ?_)
  obtain ⟨s, rfl⟩ := D.B.mem_D.1 m
  exact D.sgn_dec ..

theorem exists_degs (D : Setting p) (t) : ∃ (n : ℕ) (v : Fin n → Place p) (d : Fin n → ℕ), IsReps D.F (D.wildPlacesOfSign t) v ∧ ∑ i, d i = D.F.toSubgroup.relIndex D.sgn.ker ∧
    ∀ i, v i ∈ pPlaces p ∧ 100 ≤ d i ∧ d i ≤ D.k.toSubgroup.relIndex (v i).D := by
  obtain ⟨n, v, r, sum⟩ := exists_isReps_sum_locDeg_eq_relIndex D t
  refine ⟨n, v, _, r, sum, fun i => ?_⟩
  obtain ⟨g, -, e⟩ := r.mem i
  have w := D.B.place_mem g
  rw [e] at w
  have := D.le_locDeg D.L_le_k D.k_le_F w
  have pos : 0 < (3 * D.N) ^ 4 := by positivity
  generalize (3 * D.N) ^ 4 = a at this pos
  exact ⟨w, by omega, by rw [Place.locDeg]⟩

theorem Anti.conj_eq_zero {D : Setting p} {Q γ} (a : Anti D D.F Q γ) {g x : 𝔾 p} (hg : g ∈ D.F) (hx : x ∈ D.k) (z : γ x = 0) : γ (g * x * g⁻¹) = 0 := by
  have k {g x} (hg : g ∈ D.k) (hx : x ∈ D.k) : γ (g * x * g⁻¹) = γ x := by
    have := a.add _ (D.galois_k.conj_mem g hg.1 x hx) g hg
    rw [inv_mul_cancel_right, a.add g hg x hx] at this
    linear_combination -this
  by_cases e : g ∈ D.E.E.toSubgroup
  · rw [k ⟨hg, e⟩ hx, z]
  have c : complexConjugation p ∉ D.E.E.toSubgroup := by simpa using D.E.complex 1
  have := k (g := g * (complexConjugation p)⁻¹) ⟨mul_mem hg (D.F.inv_mem D.c_mem), (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false e (mt inv_mem_iff.1 c))⟩
    (D.galois_k.conj_mem _ D.c_mem x hx)
  rw [a.anti x hx, z, neg_zero] at this
  rw [← this]; group

theorem exists_killing (D : Setting p) (t) (X : Finset (𝔾 p)) (few : X.card < D.F.toSubgroup.relIndex D.sgn.ker) :
    ∃ γ, Anti D D.F ∅ γ ∧ (∀ x ∈ X, γ x = 0) ∧ (∀ w ∉ D.wildPlacesOfSign t, ∀ x ∈ w.I, γ x = 0) ∧ ∃ g ∈ D.k, γ g ≠ 0 := by
  choose n v f r sum wild _ le using exists_degs D t
  have ex (i) := exists_local D (wild i) (fun x m f => D.k_le_E (D.L_le_k (D.split (wild i) ⟨m, f⟩))) (le i)
  choose g a mem dual an _ unr using ex
  obtain ⟨N, lt, ⟨e⟩⟩ : ∃ N, X.card < N ∧ Nonempty (Fin N ≃ Σ i, Fin (f i)) := ⟨_, few.trans_eq sum.symm, ⟨finSigmaFinEquiv.symm⟩⟩
  obtain ⟨c, ne, z⟩ := exists_comb (fun j => a (e j).1 (e j).2) X lt
  have d (x y : Σ i, Fin (f i)) : a x.1 x.2 (g y.1 y.2) = 0 ↔ x ≠ y := by
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    obtain rfl | h := eq_or_ne i j
    · simp [dual]
    · exact iff_of_true (unr _ _ (v j) (fun ⟨g, m, e⟩ => h (r.inj _ _ g m e)) _ (mem ..).1) (by simp [h])
  obtain ⟨j, h⟩ := comb_ne_zero (fun j => a (e j).1 (e j).2) (fun j => g (e j).1 (e j).2) (fun i j => (d ..).trans e.injective.ne_iff) c ne
  refine ⟨_, Anti.comb (fun j => an (e j).1 (e j).2) c, z, fun w o x m => Finset.sum_eq_zero fun j _ => ?_, g (e j).1 (e j).2, (mem ..).2, h⟩
  rw [unr _ _ w (by rintro ⟨g, hg, rfl⟩; exact o (D.isStable_image (· = t) g hg _ (r.mem _))) x m, mul_zero]

theorem exists_gamma_at (D : Setting p) : ∃ γ, Anti D D.F ∅ γ ∧ (∀ w ∈ D.V ∪ D.half, ∀ g ∈ w.D ⊓ D.F, γ g = 0) ∧
    (∀ w ∈ pPlaces p, ∃ x ∈ w.D, x ∈ D.F ∧ (eps p x : ℤ_[p]) = 1 + p ^ D.a ∧ γ x = 0) ∧ ∃ g ∈ D.k, γ g ≠ 0 := by
  choose n v d r sum wild big _ using exists_degs D
  choose x mx ex using fun t i => D.exists_witness (wild t i)
  choose φ fr using fun t i => Place.exists_isFrob D.k (v t i)
  obtain ⟨γ, an, z, unr, ne⟩ := exists_killing D ![1, -1, 1] (.image (fun j : Bool × Σ t, Fin (n t) => cond j.1 (φ _ j.2.2) (x _ j.2.2).1) .univ) <| by
    have le (t) : n t * 100 ≤ D.F.toSubgroup.relIndex D.sgn.ker := by
      rw [← sum t]
      simpa using Finset.card_nsmul_le_sum .univ (d t) 100 fun i _ => big t i
    have le := Finset.sum_le_card_nsmul .univ _ _ fun t _ => le t
    have : D.F.toSubgroup.relIndex D.sgn.ker ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    refine Finset.card_image_le.trans_lt ?_
    simp [← Finset.sum_mul] at le ⊢
    omega
  have z (b t i) := z _ (Finset.mem_image_of_mem _ (Finset.mem_univ (b, ⟨t, i⟩)))
  refine ⟨γ, an, fun w m y hy => ?_, fun w m => ?_, ne⟩
  · obtain ⟨g, rfl, ne⟩ : ∃ g, D.B.place g = w ∧ D.sgn g ≠ ![1, -1, 1] := by
      rcases m with ⟨g, h : _ = _, e⟩ | ⟨g, h : _ = _, e⟩ <;> exact ⟨g, e, fun k => by rw [k] at h; revert h; decide⟩
    obtain ⟨i, a, ha, e⟩ := (r (D.sgn g)).surj _ ⟨g, rfl, rfl⟩
    have k : a⁻¹ * y * a ∈ D.k := by simpa using D.galois_k.conj_mem a⁻¹ (inv_mem ha) y (D.L_le_k (D.split (D.B.place_mem g) hy))
    have out : v _ i ∉ D.wildPlacesOfSign ![1, -1, 1] := by
      obtain ⟨b, h : _ = _, e⟩ := (r _).mem i
      rwa [← e, D.place_mem_oct_iff_sgn_eq, h]
    simpa [mul_assoc] using an.conj_eq_zero ha k (frob_zero an (fr _ i) (fun x m _ _ => unr _ out x m) (z true _ i) _ (Place.mem_D_smul.1 (e ▸ hy.1)) k.1 k.2)
  · obtain ⟨g, -, rfl⟩ := D.B.exists_place m
    obtain ⟨i, a, ha, e⟩ := (r (D.sgn g)).surj _ ⟨g, rfl, rfl⟩
    have k := D.K_le_k (x _ i).2
    exact ⟨_, e ▸ Place.mem_D_smul.2 (by simpa [mul_assoc] using mx _ i), (D.galois_k.conj_mem a ha _ k).1,
      by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ex], an.conj_eq_zero ha k (z false _ i)⟩

theorem exists_gamma {D : Setting p} {F} (h : D.IsExt F) : ∃ γ, Anti (D.extend h) D.F ∅ γ ∧ (∀ w ∈ D.V ∪ D.half, ∀ g ∈ w.D ⊓ D.F, γ g = 0) ∧
    (∀ w ∈ pPlaces p, ∃ g : (D.extend h).K.G, ↑g ∈ w.D ∧ (D.extend h).K.σ g ≠ 0 ∧ γ g = 0) ∧ ∃ g ∈ (D.extend h).Γ, γ g ≠ 0 := by
  obtain ⟨γ, an, triv, kill, g, m, ne⟩ := exists_gamma_at D
  have an : Anti (D.extend h) D.F ∅ γ := { an with }
  refine ⟨γ, an, triv, fun w m => ?_, exists_Γ_ne ⟨h, rfl⟩ an m ne⟩
  obtain ⟨x, d, f, e, z⟩ := kill w m
  exact ⟨⟨x, mem_K_of_D (D' := D.extend h) ⟨h, rfl⟩ m d f⟩, d, sigma_ne_zero_of_eps_eq _ e, z⟩

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
