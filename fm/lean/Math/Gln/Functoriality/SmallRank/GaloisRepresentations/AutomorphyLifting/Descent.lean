import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GlobalHypotheses
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
variable {m l : ℕ} [Fact l.Prime] {A : Type} {H H' : Subgroup G}

section
variable [Field A] [IsAlgClosed A] {r r' : Rep m A}

lemma burnside (hm : 0 < m) (hr : IsHom H r) (h : Irr H r) :
    Submodule.span A ((fun g => (r g).val) '' H) = ⊤ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Subalgebra A (Module.End A (Fin m → A)) :=
    Algebra.adjoin A ((fun g => Matrix.toLin' (r g).val) '' H)
  have hS : ∀ g ∈ H, Matrix.toLin' (r g).val ∈ S := fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have : IsSimpleModule S (Fin m → A) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases h (V.restrictScalars A) (fun g hg v hv => V.smul_mem ⟨_, hS g hg⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin m → A)) (Fin m → A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have key : ∀ f : Module.End A (Fin m → A), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin m → A)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := h.schur hm (LinearMap.toMatrix' (c.restrictScalars A)) fun g hg => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hS g hg⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g ∈ H, ∀ Y ∈ Submodule.span A ((fun g => (r g).val) '' H),
      (r g).val * Y ∈ Submodule.span A ((fun g => (r g).val) '' H) := fun g hg Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  exact Submodule.subset_span ⟨_, H.mul_mem hg hg', by simp [hr g hg g' hg']⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin m) (Fin m) A) ∈ Submodule.span A ((fun g => (r g).val) '' H) :=
    Submodule.subset_span ⟨1, H.one_mem, by simp [hr.one]⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span A ((fun g => (r g).val) '' H),
      LinearMap.toMatrix' f * Y ∈ Submodule.span A ((fun g => (r g).val) '' H) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa using hmul g hg
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

lemma brauer_nesbitt (hm : 0 < m) (hr : IsHom H r) (hr' : IsHom H r') (h : Irr H r) (h' : Irr H r')
    (e : ∀ g ∈ H, (r g).val.trace = (r' g).val.trace) : Iso H r r' := by
  classical
  let f : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A := MonoidAlgebra.lift A _ H
    ⟨⟨fun g => (r g).val, by simp [hr.one]⟩, fun a b => by simp [hr _ a.2 _ b.2]⟩
  let f' : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A := MonoidAlgebra.lift A _ H
    ⟨⟨fun g => (r' g).val, by simp [hr'.one]⟩, fun a b => by simp [hr' _ a.2 _ b.2]⟩
  have hf : ∀ g : H, f (MonoidAlgebra.of A H g) = (r g).val := fun g => by simp [f]
  have hf' : ∀ g : H, f' (MonoidAlgebra.of A H g) = (r' g).val := fun g => by simp [f']
  have sj : ∀ (r : Rep m A) (f : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A), IsHom H r →
      Irr H r → (∀ g : H, f (MonoidAlgebra.of A H g) = (r g).val) → Function.Surjective f :=
    fun r f hr h hf X => by
      have : Submodule.span A ((fun g => (r g).val) '' H) ≤ LinearMap.range f.toLinearMap :=
        Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, hf ⟨g, hg⟩⟩)
      exact this (burnside hm hr h ▸ Submodule.mem_top)
  have tr : ∀ a, (f a).trace = (f' a).trace := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [hf, hf', e g g.2]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  have kr : ∀ (f f' : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A), Function.Surjective f →
      (∀ a, (f a).trace = (f' a).trace) → ∀ a, f' a = 0 → f a = 0 := fun f f' hs tr a ha => by
    ext i j
    obtain ⟨b, hb⟩ := hs (Matrix.single j i 1)
    have := tr (a * b)
    rw [map_mul, map_mul, ha, hb] at this
    simpa [Matrix.trace_mul_single] using this
  have hk : RingHom.ker f = RingHom.ker f' := Ideal.ext fun a =>
    ⟨kr f' f (sj r' f' hr' h' hf') (fun a => (tr a).symm) a, kr f f' (sj r f hr h hf) tr a⟩
  let φ : Matrix (Fin m) (Fin m) A ≃ₐ[A] Matrix (Fin m) (Fin m) A :=
    ((Ideal.quotientKerAlgEquivOfSurjective (sj r f hr h hf)).symm.trans
      (Ideal.quotientEquivAlgOfEq A hk)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (sj r' f' hr' h' hf'))
  have hφ : ∀ a, φ (f a) = f' a := fun a => by
    have : (Ideal.quotientKerAlgEquivOfSurjective (sj r f hr h hf)).symm (f a) =
        Ideal.Quotient.mk _ a := by rw [AlgEquiv.symm_apply_eq]; rfl
    simp only [φ, AlgEquiv.trans_apply, this]; rfl
  obtain ⟨T, hT⟩ := ((Matrix.toLinAlgEquiv'.symm.trans φ).trans
    Matrix.toLinAlgEquiv').eq_linearEquivConjAlgEquiv
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv T), fun g hg => ?_⟩
  apply Matrix.GeneralLinearGroup.toLin.injective
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [eq_mul_inv_iff_mul_eq]
  have := congrArg (fun ψ => ψ (Matrix.toLinAlgEquiv' (r g).val)) hT
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
  rw [← hf ⟨g, hg⟩, hφ, hf', hf] at this
  apply Units.ext
  apply LinearMap.ext
  intro v
  have := LinearMap.congr_fun this (T v)
  simpa using this

lemma twist (hm : 0 < m) {H₀ : Subgroup G} (hr : IsHom H r) (hr' : IsHom H r')
    (hi : ∀ a ∈ H, ∀ b ∈ H, a ∉ H₀ → b ∉ H₀ → a⁻¹ * b ∈ H₀)
    (hn : ∀ a ∈ H, ∀ b ∈ H₀, a⁻¹ * b * a ∈ H₀)
    (h : Irr (H ⊓ H₀) r) (e : Iso (H ⊓ H₀) r r') :
    Iso H r r' ∨ ∃ X, ∀ g ∈ H, (g ∈ H₀ → r' g = X * r g * X⁻¹) ∧ (g ∉ H₀ → r' g = -(X * r g * X⁻¹)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨X, e⟩ := e
  by_cases hs : ∃ s ∈ H, s ∉ H₀
  swap
  · push Not at hs; exact .inl ⟨X, fun g hg => e g ⟨hg, hs g hg⟩⟩
  obtain ⟨s, hs, hs0⟩ := hs
  set Z := X⁻¹ * r' s * X * (r s)⁻¹ with hZ
  have hc : ∀ g ∈ H ⊓ H₀, Z * r g = r g * Z := fun g hg => by
    have m1 : s⁻¹ * g * s ∈ H ⊓ H₀ :=
      ⟨H.mul_mem (H.mul_mem (H.inv_mem hs) hg.1) hs, hn s hs g hg.2⟩
    have h1 := e _ m1
    rw [hr _ (H.mul_mem (H.inv_mem hs) hg.1) _ hs, hr _ (H.inv_mem hs) _ hg.1, hr.inv hs,
      hr' _ (H.mul_mem (H.inv_mem hs) hg.1) _ hs, hr' _ (H.inv_mem hs) _ hg.1, hr'.inv hs,
      e g hg] at h1
    calc Z * r g = X⁻¹ * r' s * (X * ((r s)⁻¹ * r g * r s) * X⁻¹) * X * (r s)⁻¹ := by rw [hZ]; group
      _ = r g * Z := by rw [← h1, hZ]; group
  obtain ⟨a, ha⟩ := h.schur hm Z.val fun g hg => by rw [← Units.val_mul, hc g hg, Units.val_mul]
  have descentField1 : ∀ Y : GL (Fin m) A, Z * Y = Y * Z := fun Y => Units.ext (by simp [ha])
  have hrs : r' s = X * Z * r s * X⁻¹ := by rw [hZ]; group
  have hss : s * s ∈ H ⊓ H₀ := ⟨H.mul_mem hs hs, by
    simpa using hi s⁻¹ (H.inv_mem hs) s hs (by simpa using hs0) hs0⟩
  have hZ2 : Z * Z = 1 := by
    have h1 := e _ hss
    rw [hr _ hs _ hs, hr' _ hs _ hs, hrs] at h1
    have h2 : Z * (r s * Z) * r s = r s * r s := by
      calc _ = X⁻¹ * (X * Z * r s * X⁻¹ * (X * Z * r s * X⁻¹)) * X := by group
        _ = _ := by rw [h1]; group
    rw [← descentField1, ← mul_assoc] at h2
    exact mul_right_cancel (mul_right_cancel (h2.trans (by rw [one_mul])))
  have hout : ∀ g ∈ H, g ∉ H₀ → r' g = X * Z * r g * X⁻¹ := fun g hg h0 => by
    have m1 : s⁻¹ * g ∈ H ⊓ H₀ := ⟨H.mul_mem (H.inv_mem hs) hg, hi s hs g hg hs0 h0⟩
    have h1 := e _ m1
    rw [hr _ (H.inv_mem hs) _ hg, hr.inv hs, hr' _ (H.inv_mem hs) _ hg, hr'.inv hs, hrs] at h1
    calc r' g = X * Z * r s * X⁻¹ * ((X * Z * r s * X⁻¹)⁻¹ * r' g) := by group
      _ = _ := by rw [h1]; group
  have ha2 : a * a = 1 := by
    have := congrArg (fun Y : GL (Fin m) A => Y.val ⟨0, hm⟩ ⟨0, hm⟩) hZ2
    simpa [ha] using this
  rcases mul_self_eq_one_iff.1 ha2 with rfl | rfl
  · have : Z = 1 := Units.ext (by simpa using ha)
    left; refine ⟨X, fun g hg => ?_⟩
    by_cases h0 : g ∈ H₀
    · exact e g ⟨hg, h0⟩
    · rw [hout g hg h0, this, mul_one]
  · have : Z = -1 := Units.ext (by simpa using ha)
    right; exact ⟨X, fun g hg => ⟨fun h0 => e g ⟨hg, h0⟩, fun h0 => by
      rw [hout g hg h0, this]; simp⟩⟩
end

end AutomorphyLiftingStatement
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement

lemma imaginaryQuadratic_exists_sign_generator {E₀ : Fld} (h : ImaginaryQuadratic E₀) : ∃ δ : Qb, δ ≠ -δ ∧ (∀ g : G, g ∈ Gal E₀ ↔ g δ = δ) ∧
    (∀ g : G, g δ = δ ∨ g δ = -δ) ∧ ∀ φ : Qb →+* ℂ, (starRingEnd ℂ) (φ δ) ≠ φ δ := by
  obtain ⟨d, δ, hd, hδ, rfl⟩ := h
  have h0 : δ ≠ 0 := by
    rintro rfl
    have : (d : Qb) = 0 := by simpa using hδ.symm
    exact hd.ne' (by exact_mod_cast this)
  refine ⟨δ, fun h => h0 (by linear_combination h / 2), fun g => mem_Gal_adjoin, fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hδ, map_neg, map_natCast]), fun φ h => ?_⟩
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 h
  have := congrArg φ hδ
  rw [map_pow, hx, map_neg, map_natCast] at this
  have h2 : x ^ 2 = -(d : ℝ) := by exact_mod_cast this
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [sq_nonneg x]

lemma conj_mem_gal_of_imaginaryQuadratic {E₀ : Fld} (h : ImaginaryQuadratic E₀) (a : G) {b : G} (hb : b ∈ Gal E₀) : a⁻¹ * b * a ∈ Gal E₀ := by
  obtain ⟨δ, -, h1, h2, -⟩ := imaginaryQuadratic_exists_sign_generator h
  rw [h1] at hb ⊢
  rcases h2 a with e | e <;>
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e]
    apply a.injective
    simp [hb, e]

lemma inv_mul_mem_gal_of_imaginaryQuadratic {E₀ : Fld} (h : ImaginaryQuadratic E₀) {a b : G} (ha : a ∉ Gal E₀) (hb : b ∉ Gal E₀) :
    a⁻¹ * b ∈ Gal E₀ := by
  obtain ⟨δ, -, h1, h2, -⟩ := imaginaryQuadratic_exists_sign_generator h
  rw [h1] at ha hb ⊢
  apply a.injective
  simp [(h2 a).resolve_left ha, (h2 b).resolve_left hb]

lemma exists_cc {K E₀ : Fld} (hK : TR K) (h : ImaginaryQuadratic E₀) : ∃ s ∈ Gal K, s ∉ Gal E₀ := by
  obtain ⟨δ, -, h1, -, h3⟩ := imaginaryQuadratic_exists_sign_generator h
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, fun hs => h3 φ (by rw [← hc, (h1 c).1 hs])⟩
  have := hK.2
  rw [hc]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp K.val.toRingHom)) ⟨x, hx⟩

namespace World
variable {m J : ℕ} {Q : ℕ → ℕ} {W : World m}

lemma ne_tw (H : W.Inputs J Q) (hm : m.Prime) (hm2 : m ≠ 2) {F E₀ : Fld} {τ τ' : W.Cusp} (hF : TR F)
    (hE : ImaginaryQuadratic E₀) (hτ : W.fld τ = F) (h : τ' = τ ∨ τ' = W.dual τ) : τ' ≠ W.tw E₀ τ := by
  intro e
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  have h1 := H.printed.ω_tw F E₀ τ φ hF hE hτ
  rw [← e, (hm.odd_of_ne_two hm2).neg_one_pow] at h1
  have h2 : W.ω τ' φ (-1) = W.ω τ φ (-1) := by
    rcases h with rfl | rfl
    · rfl
    · rw [H.printed.ω_dual, MonoidHom.inv_apply, ← map_inv]; simp
  rw [h2, right_eq_mul] at h1
  have := congrArg Units.val h1
  norm_num at this

theorem exists_pi (H : W.Inputs J Q) (hm : m.Prime) (hm2 : m ≠ 2) {F E₀ : Fld} {τ : W.Cusp}
    (hτ : W.SD F τ) (hE : ImaginaryQuadratic E₀) : ∃ π, W.RC F E₀ π ∧ W.bc τ π := by
  obtain ⟨π, h1, h2, h3⟩ := H.printed.ac_up F E₀ τ hτ.1 hE hτ.2.1
    (ne_tw H hm hm2 hτ.1 hE hτ.2.1 (Or.inl rfl))
  refine ⟨π, ⟨hτ.1, hE, h1, h3.trans ?_⟩, h2⟩
  have := H.printed.baseChange_dual₂ τ π h2
  rw [← hτ.2.2] at this
  exact H.printed.baseChange_unique₃ τ _ _ h2 this (H.printed.fld_dual π).symm

theorem descend (H : W.Inputs J Q) (hm : m.Prime) (hm2 : m ≠ 2) {F K E₀ : Fld} {τ π : W.Cusp}
    (hFK : F ≤ K) (hK : TR K) (hτ : W.SD F τ)
    (hirr : ∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), l ∉ B →
      Irr (Gal F) (gen (W.r τ l ι))) (hπ : W.RC F E₀ π) (hbc : W.bc τ π) (hg : W.Good K F E₀ π) :
    ∃ τK, W.SD K τK ∧ ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
      Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι)) := by
  obtain ⟨l₀, _, ι₀, Pi, hPi, h0⟩ := hg
  rw [sup_eq_left.2 hFK] at hPi h0
  have hE := hπ.2.1
  have hle : F ⊔ E₀ ≤ K ⊔ E₀ := sup_le_sup_right hFK _
  obtain ⟨B, hB⟩ := hirr
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  have := Fact.mk hl
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have hlB : l ∉ B := fun h => by have := Finset.le_sup (f := id) h; simp at this; omega
  have h1 := H.compat.one_all π Pi (Or.inl ⟨_, _, hπ⟩) (Or.inl ⟨_, _, hPi⟩)
    (by rw [hπ.2.2.1, hPi.2.2.1]; exact hle) l₀ ι₀ (by rw [hPi.2.2.1]; exact h0) l ι
  rw [hPi.2.2.1] at h1
  have h2 := ((H.printed.baseChange_galoisRep F E₀ τ π hτ hπ hbc l ι).mono (Gal_anti hle)).trans h1
  have hhom : IsHom (Gal K) (gen (W.r τ l ι)) :=
    ((H.compat.rep τ (Or.inr ⟨_, hτ⟩) l ι).1.gen).mono (by rw [hτ.2.1]; exact Gal_anti hFK)
  obtain ⟨s, hs1, hs2⟩ := exists_cc hK hE
  have hc : W.cj Pi = Pi := by
    refine H.printed.smo K E₀ Pi l ι hPi s hs1 hs2 (h2.symm.trans ?_)
    obtain ⟨X, hX⟩ := h2
    refine ⟨X * gen (W.r τ l ι) s, fun g hg => ?_⟩
    rw [Gal_sup] at hg hX
    have h3 : s * g * s⁻¹ ∈ Gal E₀ := by simpa using conj_mem_gal_of_imaginaryQuadratic hE s⁻¹ hg.2
    beta_reduce
    rw [hX _ ⟨(Gal K).mul_mem ((Gal K).mul_mem hs1 hg.1) ((Gal K).inv_mem hs1), h3⟩,
      hhom _ ((Gal K).mul_mem hs1 hg.1) _ ((Gal K).inv_mem hs1),
      hhom _ hs1 _ hg.1, hhom.inv hs1]
    group
  obtain ⟨τ', h3, h4⟩ := H.printed.ac_down K E₀ Pi hK hE hPi.2.2.1 hc
  have h5 := H.printed.baseChange_dual₂ _ _ h4
  rw [← hPi.2.2.2, hc] at h5
  have hsd : W.SD K τ' := ⟨hK, h3, ((H.printed.ac_fibre K E₀ τ' _ Pi hK hE hPi.2.2.1 h3
    ((H.printed.fld_dual τ').trans h3) h4 h5).resolve_right
      (ne_tw H hm hm2 hK hE h3 (Or.inr rfl))).symm⟩
  have h6 := h2.trans (H.printed.baseChange_galoisRep K E₀ τ' Pi hsd hPi h4 l ι).symm
  have hfd : FiniteDimensional ℚ ↥(K ⊔ E₀) := by
    obtain ⟨d, δ, -, -, rfl⟩ := hE
    have := hK.1; have := fd_adjoin δ
    exact IntermediateField.finiteDimensional_sup _ _
  have h7 := H.l12 F τ l ι (K ⊔ E₀) hτ (hB l ι hlB) hfd (hFK.trans le_sup_left)
  rw [Gal_sup] at h6 h7
  have fin : ∀ τK, W.SD K τK → Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι)) →
      ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
        Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι)) := fun τK hK' e l' _ ι' => by
    have := H.compat.one_all τ τK (Or.inr ⟨_, hτ⟩) (Or.inr ⟨_, hK'⟩)
      (by rw [hτ.2.1, hK'.2.1]; exact hFK) l ι (by rw [hK'.2.1]; exact e) l' ι'
    rwa [hK'.2.1] at this
  rcases twist hm.pos hhom (h3 ▸ (H.compat.rep τ' (Or.inr ⟨_, hsd⟩) l ι).1.gen)
    (fun a _ b _ ha hb => inv_mul_mem_gal_of_imaginaryQuadratic hE ha hb) (fun a _ b hb => conj_mem_gal_of_imaginaryQuadratic hE a hb) h7 h6 with e | ⟨X, hX⟩
  · exact ⟨τ', hsd, fin τ' hsd e⟩
  · obtain ⟨h8, h9⟩ := H.printed.tw_sd K E₀ τ' hsd hE
    obtain ⟨Y, hY⟩ := h9 l ι
    refine ⟨_, h8, fin _ h8 ⟨Y * X, fun g hg => ?_⟩⟩
    by_cases h : g ∈ Gal E₀
    · rw [(hY g hg).1 h, (hX g hg).1 h]; group
    · rw [(hY g hg).2 h, (hX g hg).2 h, mul_neg, neg_mul, neg_neg]; group

end World
end AutomorphyLiftingStatement
end
