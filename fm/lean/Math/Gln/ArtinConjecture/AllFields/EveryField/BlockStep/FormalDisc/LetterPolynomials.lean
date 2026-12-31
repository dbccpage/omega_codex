import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace Dv
variable {p h : ℕ} {ι ι' A B C 𝔄 𝔅 k κ : Type*} [CommRing A] [CommRing B] [CommRing C] [Ring 𝔄] [Algebra C 𝔄] [Ring 𝔅] [Algebra B 𝔅] [Field k] [Field κ]

def pmul (P Q : List ι →₀ A) : List ι →₀ A := P.sum fun w c => Q.sum fun w' c' => .single (w ++ w') (c * c')

def letterPowerProduct (m : ℕ) (a : List ι →₀ A) (ℓ : ι →₀ A) (b : List ι →₀ A) : List ι →₀ A := pmul ((pmul · (ℓ.mapDomain ([·])))^[m] a) b

variable (f : A →+* C) (v : ι → 𝔄) (P Q : List ι →₀ A) (ℓ : ι →₀ A)

theorem evalPoly_pmul : evalWords f v (pmul P Q) = evalWords f v P * evalWords f v Q := by
  simp only [evalWords, Finsupp.sum_mul]
  simp [-Finsupp.single_mul, pmul, Finsupp.sum_sum_index, add_smul, Finsupp.mul_sum, smul_smul, mul_comm]

theorem evl_mapDomain (g : ι → ι') (v : ι' → 𝔄) : evalLetters f v (ℓ.mapDomain g) = evalLetters f (v ∘ g) ℓ := Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])

theorem evp_mapDomain₂ (g : ι → ι') (v : ι' → 𝔄) : evalWords f v (P.mapDomain (List.map g)) = evalWords f (v ∘ g) P :=
  (evl_mapDomain f P (List.map g) fun w => (w.map v).prod).trans (by simp [evalLetters, evalWords])

theorem evp_zpol_eq_mul_pow_mul (m) : evalWords f v (letterPowerProduct m P ℓ Q) = evalWords f v P * evalLetters f v ℓ ^ m * evalWords f v Q := by
  have : evalWords f v (ℓ.mapDomain ([·])) = evalLetters f v ℓ := (evl_mapDomain f ℓ ([·]) fun w => (w.map v).prod).trans (by simp [evalLetters])
  rw [letterPowerProduct, evalPoly_pmul]; congr 1
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', evalPoly_pmul, ih, this, pow_succ, mul_assoc]

theorem evl_mapRange (g : B → A) (z) (ℓ : ι →₀ B) : evalLetters f v (ℓ.mapRange g z) = evalLetters (f ∘ g) v ℓ := Finsupp.sum_mapRange_index (by simp)
theorem evp_mapRange (g : B → A) (z) (P : List ι →₀ B) : evalWords f v (P.mapRange g z) = evalWords (f ∘ g) v P := Finsupp.sum_mapRange_index (by simp)

theorem map_evalLetters (Ψ : 𝔄 →+* 𝔅) (f : A → C) (g : A → B) (e : ∀ c, Ψ (algebraMap C 𝔄 (f c)) = algebraMap B 𝔅 (g c)) : Ψ (evalLetters f v ℓ) = evalLetters g (fun ν => Ψ (v ν)) ℓ := by
  simp [evalLetters, Finsupp.sum, Algebra.smul_def, e]

theorem ringHom_map_evp (Ψ : 𝔄 →+* 𝔅) (f : A → C) (g : A → B) (e : ∀ c, Ψ (algebraMap C 𝔄 (f c)) = algebraMap B 𝔅 (g c)) : Ψ (evalWords f v P) = evalWords g (fun ν => Ψ (v ν)) P := by
  simp [evalWords, Finsupp.sum, Algebra.smul_def, e, map_list_prod, Function.comp_def]

theorem evp_matrix_map [Algebra B C] (g : A →+* B) (v : ι → Matrix (Fin h) (Fin h) A) :
    evalWords id (fun ν => (v ν).map ((algebraMap B C).comp g)) (P.mapRange g g.map_zero) = (evalWords id v P).map ((algebraMap B C).comp g) :=
  (evp_mapRange (.id B) ..).trans (ringHom_map_evp v P ((algebraMap B C).comp g).mapMatrix id g fun c => by ext i j; by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e]).symm

theorem evalWords_smul (c : A) : evalWords f v (c • P) = f c • evalWords f v P := by simp [evalWords, Finsupp.sum_smul_index, Finsupp.smul_sum, mul_smul]

variable (A) in
theorem exists_den [IsDomain A] [Algebra A k] [IsFractionRing A k] (P : ι →₀ k) : ∃ c ≠ (0 : A), ∃ Q : ι →₀ A, Q.mapRange (algebraMap A k) (map_zero _) = algebraMap A k c • P := by
  obtain ⟨c, e⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) P.support P
  refine ⟨c, by simp, (Finsupp.range_mapRange _ _).ge fun i => ?_⟩
  by_cases z : P i = 0
  · simp [z]
  · simpa [IsLocalization.IsInteger] using e i (by simpa)

theorem idem_map {v : ι → Matrix (Fin h) (Fin h) k} {θ 𝒯 e} (H : IsIdem p v θ 𝒯 e) (j : k →+* κ) {v' : ι → _} {θ' : ι → _} (hv : ∀ ν, (v ν).map j = v' ν) (hθ : ∀ ν, j (θ ν) = θ' ν) :
    IsIdem p v' θ' 𝒯 (e.mapRange j j.map_zero) := by
  obtain rfl : _ = v' := funext hv
  obtain rfl : _ = θ' := funext hθ
  obtain ⟨m, a, b, ζ, ab, ba, r, t⟩ := H.tri
  refine ⟨fun w m => H.even w (Finsupp.support_mapRange m), (evp_mapRange (.id κ) ..).trans ((ringHom_map_evp θ e j id j fun _ => rfl).symm.trans (by simp [H.one])), m, a.map j, b.map j, j ∘ ζ,
    ?_, by simp [-Matrix.map_mul, ← Matrix.map_mul, ba], funext fun i => by simpa using congr(j ($r i)), fun w m i l le => ?_⟩
  · rw [← Matrix.map_mul, ab]; exact (evp_matrix_map (C := κ) e j v).symm
  · have := map_list_prod j.mapMatrix (w.map v)
    simp only [List.map_map, Function.comp_def, RingHom.mapMatrix_apply] at this
    rw [← this, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, t w m i l le]
    simp [apply_ite j, map_list_prod, Function.comp_def]

end Dv

end ArtinAllFields.EF.BlockStep₂
