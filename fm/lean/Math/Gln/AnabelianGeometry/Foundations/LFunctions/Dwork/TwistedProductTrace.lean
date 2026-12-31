import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.SlopeBaseChange
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open DworkRamifiedWittVectors
def TwistedProductTrace {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (F : ℕ → R →+* R') (n : ℕ) (Φ : Matrix ι ι R) : R' :=
  (((List.range n).map fun i => Φ.map (F i)).prod).trace
private theorem map_trace_twisted_prod {R R' R'' ι : Type} [CommRing R] [CommRing R'] [CommRing R''] [Fintype ι] (F : ℕ → R →+* R') (G : R' →+* R'') (n : ℕ) (Φ : Matrix ι ι R) :
    G (((List.range n).map fun i => Φ.map (F i)).prod).trace = (((List.range n).map fun i => Φ.map fun x => G (F i x)).prod).trace := by
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  rfl
theorem twistedProductTrace_fin {p : ℕ} [Fact p.Prime] (E : ℤ[X]) {A A' Ω Q : Type} [CommRing A] [CommRing A'] [CommRing Ω] [CommRing Q] (k : ℕ) (hk : 1 ≤ k)
    (ι : A →+* A') (σ : A' ≃+* A') (f : A' →+* Ω) (I : Q →+* Ω) (hI : Function.Injective I) (gC : Dg p (expand ℤ k E) Ω) (gQ : Dg p (expand ℤ k E) Q)
    (Φ : ℕ → ℕ → RamifiedWittVector₂ p E A) (N : ℕ) (d s : Fin N → ℕ) (W : (i : Fin N) → GL (Fin (d i)) (RamifiedWittVector₂ p (expand ℤ k E) A')) (b e m H₁ : ℕ)
    (hf : f.comp ((σ : A' →+* A') ^ m) = f)
    (hH₁ : ∀ h', H₁ ≤ h' → ∀ (R' : Type) [CommRing R'] [IsDomain R'] (F : RamifiedWittVector₂ p (expand ℤ k E) A' →+* R'), F (la p _ A') ≠ 0 → (∀ x, F ((sg _ σ)^[m] x) = F x) →
        F (la p _ A') ^ ((k * (E.natDegree * (b * e)) + 1) * m) ∣ nrm (sg _ σ) F m (cut (fun u w => mp _ ι (up E k A (Φ u w))) h') -
          ∑ i, F (la p _ A') ^ (s i * m) * nrm (sg _ σ) F m (W i).val)
    (t₀ : RamifiedWittVector₂ p E Q) (t : Fin N → RamifiedWittVector₂ p (expand ℤ k E) Q)
    (hc : ∀ c, ∃ H₀, ∀ h, H₀ ≤ h → la p E Ω ^ c ∣ TwistedProductTrace (fun i => mp E ((f.comp ((σ : A' →+* A') ^ i)).comp ι)) m (cut Φ h) - mp E I t₀)
    (ht : ∀ j c, la p _ Ω ^ c ∣ TwistedProductTrace (fun i => mp _ (f.comp ((σ : A' →+* A') ^ i))) m (W j).val - mp _ I (t j))
    (em' : RamifiedWittVector₂ p (expand ℤ k E) Q →+* PadicAlgCl p) (n1 : ∀ x, ‖em' x‖ ≤ 1) :
    ‖em' (up E k Q t₀) - ∑ i, em' (la p _ Q) ^ (s i * m) * em' (t i)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ (b * (e * m)) := by
  have := gC.dom
  generalize hc' : (k * (E.natDegree * (b * e)) + 1) * m = c at hH₁
  obtain ⟨H₀, hH₀⟩ := hc c
  have it : ∀ i x, mp (p := p) (expand ℤ k E) f ((sg _ σ)^[i] x) = mp _ (f.comp ((σ : A' →+* A') ^ i)) x := fun i x => by rw [sg_iterate_eq_mp_pow, mp_mp]
  have a1 := hH₁ (max H₀ H₁) (le_max_right _ _) _ (mp _ f) (by rw [ramifiedWittMap_root]; exact gC.ne) (fun x => by
    rw [it, hf])
  have a2 := map_dvd (up E k Ω) (hH₀ (max H₀ H₁) (le_max_left _ _))
  rw [map_pow, map_sub, ramifiedExtensionMap_root_eq_pow, TwistedProductTrace, map_trace_twisted_prod, up_mp] at a2
  have a3 := fun i => ht i c
  rw [ramifiedWittMap_root] at a1
  have a2' : la p _ Ω ^ c ∣ nrm (sg _ σ) (mp _ f) m (cut (fun u w => mp _ ι (up E k _ (Φ u w))) (max H₀ H₁)) -
      mp _ I (up E k _ t₀) := by
    refine (pow_dvd_pow_of_dvd (dvd_pow_self _ (by omega : k ≠ 0)) c).trans ?_
    convert a2 using 2
    unfold nrm
    congr 3
    funext i
    ext u w
    simp only [cut, Matrix.map_apply, Matrix.of_apply]
    rw [it, mp_mp, up_mp]
  have a3' : ∀ i, la p _ Ω ^ c ∣ nrm (sg _ σ) (mp _ f) m (W i).val - mp _ I (t i) := fun i => by
    unfold nrm
    simp only [it]
    exact a3 i
  have a4 : mp _ I (la p _ Q) ^ c ∣ mp _ I (up E k _ t₀ - ∑ i, la p _ Q ^ (s i * m) * t i) := by
    have := dvd_add (dvd_sub a1 a2') (Finset.dvd_sum (s := Finset.univ) fun i _ => (a3' i).mul_left (la p _ Ω ^ (s i * m)))
    simp only [map_sub, map_sum, map_mul, map_pow, ramifiedWittMap_root]
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    convert this using 1
    ring
  have a5 := pow_dvd_of_map_pow_dvd_map _ _ (by rw [ramifiedWittMap_root]; exact gC.ne) (gQ.desc gC _ hI) c _ a4
  have a6 := pow_dvd_pow_of_dvd gQ.dvd (b * (e * m))
  rw [← pow_mul, natDegree_expand] at a6
  obtain ⟨y, hy⟩ := (a6.trans (pow_dvd_pow _ (show E.natDegree * k * (b * (e * m)) ≤ c by rw [← hc']; exact Nat.le.intro (k := m) (by ring)))).trans a5
  have a7 := congrArg em' hy
  simp only [map_sub, map_sum, map_mul, map_pow, map_natCast] at a7
  rw [a7, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (n1 y)
end PadicSections.G.FunctionFieldLanglands.DworkTheory
