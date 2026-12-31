import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.CanonicalBundle
import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.ExactQuasiIsogeny
import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.DividedFrobeniusQuasiIsogeny
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.HasseInvariants

noncomputable section

namespace ArthurParameters.Ambient.Legs

open RamanujanBound RamanujanBound.Witt Matrix Zip Gauge Hasse

variable (𝔖 : Legs) {S S' K : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] [Field K] [Algebra 𝔖.k K] {m : ℕ}

abbrev shape : Shape where
  p := 𝔖.F.p
  N := 𝔖.N
  C l := bif l then 𝔖.Tᶜ else 𝔖.T
  e l := bif l then 𝔖.F.f - 3 + 1 else 2
  two_lt l := lt_of_le_of_lt (by have := 𝔖.four_le; cases l <;> simp; omega) (Nat.lt_pow_self 𝔖.F.p_prime.one_lt)

variable {𝔖} (x : 𝔖.Window S) (h : 𝔖.Gauge S) (a : S →ₐ[𝔖.k] S')

theorem corank_le {F : Local} [PerfectRing K F.p] {ι : F.𝔽 →+* K} {N : ℕ} {P : Mat N (Witt ι)} (f : K ≃+* K) (h : P.det ∣ ϖ ι ^ m) :
    N - (P.map (f.toRingHom.comp res)).rank ≤ m := by
  let ρ := (f.toRingHom.comp (res (ι := ι))).mapMatrix (m := Fin N)
  obtain ⟨V, U, e, v, u, k⟩ := exists_rank_normal_form (ρ P)
  obtain ⟨U, rfl⟩ : ∃ U', ρ U' = U := ⟨U.map (teich ι <| f.symm ·), by ext; simp [ρ]⟩
  obtain ⟨V', v⟩ := v.exists_left_inv
  replace k := congr(V' * $k)
  rw [← mul_assoc, ← mul_assoc, v, one_mul, ← map_mul] at k
  obtain ⟨G, g⟩ := exists_mul_wt (G := P * U) (T := Finset.univ.map (Function.Embedding.inr.trans e.symm.toEmbedding)) fun i j m => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 m
    refine f.map_eq_zero_iff.1 (congr($k i (e.symm (.inr j))).trans (mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)))
    rcases h : e a with _ | _ <;> simp [h]
  replace u : IsUnit U.det := Witt.isUnit_iff.2 <| by simpa [ρ, isUnit_iff_isUnit_det, ← RingHom.map_det, -RingHom.mapMatrix_apply] using u
  have := (u.dvd_mul_right.1 (Dvd.intro_left _ ((det_mul ..).symm.trans (congr(det $g).trans (det_mul ..))))).trans h
  rw [wt, det_diagonal, Finset.prod_ite_mem_eq, Finset.prod_const, pow_dvd_pow_iff irreducible_ϖ.ne_zero irreducible_ϖ.not_isUnit] at this
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using! this

namespace Window

def zip : 𝔖.shape.Point S := fun l => bif l then .map res x.U else .map res x.V

theorem zip_map : (x.map a).zip = x.zip.map a.toRingHom := funext fun l => by cases l <;> rfl

def iso : 𝔖.shape.Iso x.zip (h • x).zip where
  h := zip ⟨lin₁ h, lin₀ h⟩
  Φ := zip ⟨Φ₀ h, Φ₁ h⟩
  link
    | false => ⟨fun _ a _ b => res_lin₀ h a b, by simp +contextual [Sends, zip, coe_Φ₀, Step.conj_apply],
        fun i j e => by by_cases b : j ∈ 𝔖.T <;> simp_all [zip, coe_Φ₀, Step.conj_apply]⟩
    | true => ⟨fun _ a _ b => res_lin₁ h (by simpa using a) (by simpa using b), by simp +contextual [Sends, zip, coe_Φ₁, Step.conj_apply],
        fun i j e => by by_cases b : j ∈ 𝔖.T <;> simp_all [zip, coe_Φ₁, Step.conj_apply]⟩
  eq l := by cases l <;> simp [zip, smul_U, smul_V]

theorem char_iso : (x.iso h).char = (hodge₁ h * ((hodge₀ h)⁻¹ * volume (lin₀ h))).1 := by
  rw [Shape.Iso.char, Fintype.prod_bool, Units.val_mul, ← det_outer₀, coe_hodge₁, show (𝔖.shape.C true)ᶜ = 𝔖.T from compl_compl _]
  rw [← det_submatrix_equiv_self (Equiv.subtypeEquivRight fun _ => Finset.mem_compl (s := 𝔖.T)) (outer₀ h), principalMinor, principalMinor]
  congr!

def ratio : Sˣ := (volume x.U ^ 𝔖.F.p ^ (𝔖.F.f - 3 + 1) * volume x.V)⁻¹ ^ 𝔖.N * x.unit ^ 𝔖.T.card

theorem ratio_map : (x.map a).ratio = x.ratio.map a.toMonoidHom := by
  simp only [ratio, unit_map, map_mul, map_pow, map_inv, show volume (x.map a).U = _ from volume_map _ (𝔖.map_ι₁ a) x.U,
    show volume (x.map a).V = _ from volume_map _ (𝔖.map_ι₀ a) x.V]

theorem ratio_smul : (h • x).ratio.1 = ((char h).1 * (x.iso h).char ^ 𝔖.N) ^ (𝔖.F.q - 1) * x.ratio.1 := by
  rw [char_iso]; norm_cast
  have q : ((𝔖.F.q - 1 : ℕ) : ℤ) = 𝔖.F.p ^ (𝔖.F.f - 3 + 1) * 𝔖.F.p ^ 2 - 1 := by
    have := 𝔖.four_le
    rw [Nat.cast_sub 𝔖.F.one_lt_q.le, 𝔖.F.q_eq, ← pow_add, show 𝔖.F.f - 3 + 1 + 2 = 𝔖.F.f by omega]; simp
  simp only [ratio, unit_smul, char_eq, smul_U, smul_V, map_mul, map_inv, volume_Φ₀, volume_Φ₁]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div, ← natCast_zsmul, q]; push_cast; module

variable {x}

theorem IsNear.map : x.IsNear m → (x.map a).IsNear m := fun ⟨G, H, P, P', e, z, g, p⟩ =>
  ⟨G.map (𝔖.map₀ a), H.map (𝔖.map₀ a), P, P', by
    rw [slope_map, ← Matrix.map_mul, ← e]; ext1 i j; simpa using! congrArg (ϖ _ * ·) (map_σ ..).symm,
    by simp +contextual [z], by rw [← Matrix.map_mul, g]; ext1; simp, p⟩

theorem IsNear.below [PerfectRing K 𝔖.F.p] {x : 𝔖.Window K} : x.IsNear m → Shape.Below (2 * (𝔖.T.card * m) + 1) x.zip := by
  rintro ⟨G, H, P, P', e, z, gh, pp, det⟩
  have := charP_of_injective_algebraMap' 𝔖.k (A := K) 𝔖.F.p
  obtain ⟨G', g⟩ := exists_mul_wt z
  let U : GL (Fin 𝔖.N) (𝔖.W₀ K) := .map (𝔖.step₁ K).φ.toRingHom x.U
  let D := wt (𝔖.ι₀ K) 𝔖.T
  replace det : (G * H).det ∣ ϖ _ ^ m := by simpa [gh, RingHom.map_det] using map_dvd (algebraMap _ (𝔖.W₀ K)) det
  have reg {A B : Mat 𝔖.N (𝔖.W₀ K)} {n} (h : (A * B).det ∣ ϖ _ ^ n) : IsRegular A :=
    isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (isRegular_ϖ.pow n).ne_zero (det_mul A B ▸ h)))).left
  have cancel {t} {A B : Mat 𝔖.N (𝔖.W₀ K)} : A * wt _ t = B * wt _ t → A = B := ((reg (n := 𝔖.N) (by rw [wt_mul_compl]; simp)).right ·)
  obtain ⟨G₁, a⟩ : ∃ G₁, G₁ * U.1 * D = G.map σ := ⟨G'.map σ * U⁻¹.1, by rw [U.inv_mul_cancel_right, ← g, Matrix.map_mul, map_wt]⟩
  have c : G * x.V.1 = G₁ * D := cancel (t := 𝔖.Tᶜ) <| U.mul_left_inj.1 <| cancel (t := 𝔖.T) <| by
    have e : ϖ (𝔖.ι₀ K) • G.map σ = G * x.V.1 * wt (𝔖.ι₀ K) 𝔖.Tᶜ * U.1 * wt (𝔖.ι₀ K) 𝔖.T := by simpa only [slope, ← mul_assoc] using! e
    refine e.symm.trans ?_
    rw [mul_assoc G₁, wt_mul_compl, ← a]; simp [D]
  have p₁ : G₁ * (U.1 * D * H.map σ) = G * H := by simp only [← mul_assoc, a, ← Matrix.map_mul, gh]; ext1; simp
  have d : D * x.V⁻¹.1 * H = U.1 * D * H.map σ := (reg (p₁ ▸ det)).left <| by
    beta_reduce; rw [p₁]; simp only [← mul_assoc, ← c, Units.mul_inv_cancel_right]
  obtain ⟨Z, k⟩ : ∃ Z, H * Z * G = ϖ (𝔖.ι₀ K) • 1 := ⟨P'.map (algebraMap _ _), (reg det).left <| by
    simp only [← mul_assoc, gh, ← Matrix.map_mul, pp, Matrix.map_smul' _ _ _ (map_mul (algebraMap 𝔖.F.O (𝔖.W₀ K)))]; simp⟩
  have u : H * (Z * G') = wt _ 𝔖.Tᶜ := cancel (t := 𝔖.T) (by rw [wt_compl_mul, ← k, ← g]; simp only [mul_assoc])
  have v : x.V⁻¹.1 * (H * Z) * G₁ = wt _ 𝔖.Tᶜ := cancel (t := 𝔖.T) <| by
    rw [wt_compl_mul, mul_assoc, ← c, mul_assoc, ← mul_assoc (H * Z), k]; simp
  let f := (iterateFrobeniusEquiv K 𝔖.F.p (𝔖.F.f - 3 + 1)).symm
  let ρ : 𝔖.W₀ K →+* K := f.toRingHom.comp res
  have r₁ (A : Mat 𝔖.N _) : (A.map ρ).map (· ^ 𝔖.F.p ^ (𝔖.F.f - 3 + 1)) = A.map res := Matrix.ext fun _ _ => f.symm_apply_apply _
  have rU : U.1.map ρ = (x.zip true).1 := Matrix.ext fun _ _ => f.apply_symm_apply _
  have rσ (A : Mat 𝔖.N (𝔖.W₀ K)) : (A.map σ).map ρ = (A.map res).map (· ^ 𝔖.F.p ^ 2) :=
    Matrix.ext fun _ _ => (congrArg ρ (φ_φ _).symm).trans (f.apply_symm_apply _)
  have rD (t : Finset (Fin 𝔖.N)) : (wt _ t).map ρ = proj K tᶜ ∧ (wt (𝔖.ι₀ K) t).map res = proj K tᶜ := by simp [wt, proj, ρ, apply_ite res]
  refine Shape.below_of_near (G₀ := G.map res) (G₁ := G₁.map ρ) (H₀ := H.map res) (H₁ := (U.1 * D * H.map σ).map ρ) (Z₀ := (Z * G').map res)
    (Z₁ := (x.V⁻¹.1 * (H * Z)).map ρ) rfl ?_ ?_ ?_ ?_ (by rw [← Matrix.map_mul, u, (rD _).2]; simp) (by rw [← Matrix.map_mul, v, (rD _).1]; simp)
    (le_trans (Nat.sub_le_sub_left ?_ _) (corank_le (.refl K) det)) (le_trans (Nat.sub_le_sub_left ?_ _) (corank_le f det))
  · simpa only [Matrix.map_mul, rU, rσ, D, rD] using! congr(($a).map ρ)
  · simp only [Matrix.map_mul, rU, rσ, D, rD]; rfl
  · simpa only [Matrix.map_mul, D, rD, Bool.cond_true, r₁] using! congr(($c).map res)
  · simp only [Bool.cond_true, r₁, ← d]; simp only [Matrix.map_mul, D, rD]; rfl
  · rw [Matrix.map_mul]; exact rank_mul_le_left ..
  · rw [← p₁, Matrix.map_mul]; exact rank_mul_le_right ..

theorem IsNear.hasse [IsReduced S] (h : x.IsNear m) {j : ℕ} (l : j + 2 * (𝔖.T.card * m) < 𝔖.shape.dim) : x.zip.hasse 𝔖.k j = 0 :=
  IsNilpotent.eq_zero <| Shape.isNilpotent_of_fields 𝔖.k fun K _ _ f => (algebraMap K (AlgebraicClosure K)).injective <| by
    have := charP_of_injective_algebraMap' 𝔖.k (A := AlgebraicClosure K) 𝔖.F.p
    have := (Shape.below_iff (𝔗 := 𝔖.shape) 𝔖.k (j := j + 1)).1 ((h.map ((IsScalarTower.toAlgHom _ K (AlgebraicClosure K)).comp f)).below.mono (by omega)) j (by simp)
    rw [zip_map, Shape.Point.hasse_map] at this; rwa [map_zero]

end Window

end ArthurParameters.Ambient.Legs
