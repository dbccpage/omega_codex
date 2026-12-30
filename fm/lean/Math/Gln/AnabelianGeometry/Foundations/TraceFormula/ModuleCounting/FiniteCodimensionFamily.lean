import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.IdealOfRationalPoint
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} (C : CoordinateChart K) [Fact C.p.Prime] (T : Finset (P ka K))

def IsCodimensionFamily (σ : Type) (c : ℕ) (Q : (X : Ce ka K) → (σ → X.kb) → Prop) (M : (X : Ce ka K) → (σ → X.kb) → AffineRingSubmodule X T k) : Prop :=
  ∃ s₀ : K, s₀ ≠ 0 ∧ IsPolynomialModuleFamily C T s₀ Q M ∧ ∀ X a, X.IsValidConstantExtension → Q X a → HasCodimension X T c (M X a)
def IsCharacterSumInFamilies (Y : ConstantExtensionFamily ka K) {ζ : Type} (a₀ : ∀ γ, ζ → (Y.X γ).kb) (c c' : ℕ) (Φ : ∀ γ, AffineRingSubmodule (Y.X γ) T k → AffineRingSubmodule (Y.X γ) T k → HR.Qb) : Prop :=
  ∀ (σ : Type) [Fintype σ] (e : ζ → σ) Q M Q' M', IsCodimensionFamily C T σ c Q M → IsCodimensionFamily C T σ c' Q' M' →
    IsCharacterSumOn C Y σ (fun γ a => a ∘ e = a₀ γ ∧ Q _ a ∧ Q' _ a) fun γ a => Φ γ (M _ a) (M' _ a)
variable {C T} {S : ValuationSubringSet K} {σ τ ζ : Type} {Y : ConstantExtensionFamily ka K} {c c' : ℕ} {a₀ : ∀ γ, ζ → (Y.X γ).kb} {Φ : ∀ γ, AffineRingSubmodule (Y.X γ) T k → AffineRingSubmodule (Y.X γ) T k → HR.Qb}

theorem hasCodimension_if {p q : Prop} {d : Decidable p} {e : Decidable q} {x : HR.Qb} (h : p ↔ q) : @ite _ p d x 0 = @ite _ q e x 0 := if_congr h rfl rfl

theorem isCodimensionFamily_comp {Q} {M : (X : Ce ka K) → (σ → X.kb) → AffineRingSubmodule X T k} (h : IsCodimensionFamily C T σ c Q M) (e : σ → τ) :
    IsCodimensionFamily C T τ c (fun X a => Q X (a ∘ e)) fun X a => M X (a ∘ e) := by
  obtain ⟨s₀, h0, ⟨-, ⟨r, g, s, h2, h3, h4⟩, h5⟩, h6⟩ := h
  exact ⟨s₀, h0, ⟨d1_congr (h5 τ e (fun _ _ => 0) fun _ => polynomialFamily_zero) (by simp),
    ⟨r, fun X a => g X (a ∘ e), fun X a => s X (a ∘ e), fun i j => polyFamily_rename (h2 i j) e, polyFamily_rename h3 e, fun X a => h4 X _⟩,
    fun ρ e' v hv => h5 ρ (e' ∘ e) v hv⟩, fun X a => h6 X _⟩

theorem hasCodimension_sum (H : DefinabilityHypotheses ka C S T) (c : ℕ) {G : ∀ γ, (σ → (Y.X γ).kb) → Prop} (F : ∀ γ, (σ → (Y.X γ).kb) → AffineRingSubmodule (Y.X γ) T k → HR.Qb)
    (hs : ∀ γ a N, G γ a → F γ a N ≠ 0 → HasCodimension _ T c N)
    (hF : ∀ (m : ℕ) Q M, IsCodimensionFamily C T (σ ⊕ Fin m) c Q M → IsCharacterSumOn C Y (σ ⊕ Fin m) (fun γ a => G γ (a ∘ Sum.inl) ∧ Q _ a) fun γ a => F γ (a ∘ Sum.inl) (M _ a)) :
    IsCharacterSumOn C Y σ G fun γ a => ∑ᶠ N, F γ a N := by
  obtain ⟨n, m, s₀, Q, M, h0, h1, h2⟩ := H.ms ka K C S T H.ok H.hT k c
  have hf : ∀ i, IsCodimensionFamily C T (σ ⊕ Fin m) c _ _ := fun i =>
    isCodimensionFamily_comp ⟨s₀, h0, h1 i, fun X a hX q => (h2 X _ hX).1.2 ⟨i, a, q, rfl⟩⟩ Sum.inr
  refine isCharacterSumOn_mono (isCharacterSumOn_sum_and_prod H Finset.univ _ fun i _ => isCharacterSumOn_finsum H (isCharacterSumOn_ite H (hf i).choose_spec.2.1.1 (hF m _ _ (hf i)))).1
    fun γ a g => ⟨g, ?_⟩
  have := (Y.ok γ).1
  have := Fintype.ofFinite (Y.X γ).kb
  simp only [finsum_eq_sum_of_fintype, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [← Fintype.sum_prod_type', ← finsum_eq_sum_of_fintype]
  refine finsum_eq_finsum_of_rel (fun y N => Q y.1 _ y.2 ∧ M y.1 _ y.2 = N) _ _ ?_ (fun y hy => ⟨_, (ite_ne_right_iff.1 hy).1, rfl⟩) (fun N hN => ?_) ?_ ?_
  · rintro y _ ⟨q, rfl⟩; exact if_pos q
  · obtain ⟨i, z, hz⟩ := (h2 _ N (Y.ok γ)).1.1 (hs γ a N g hN)
    exact ⟨(i, z), hz⟩
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro y y' N ⟨q, e⟩ ⟨q', e'⟩
    exact Prod.ext_iff.2 ((h2 _ N (Y.ok γ)).2 _ _ _ _ q q' (e.trans e'.symm))

theorem hasCodimension_swap (h : IsCharacterSumInFamilies C T Y a₀ c c' Φ) : IsCharacterSumInFamilies C T Y a₀ c' c fun γ A B => Φ γ B A := fun σ _ e Q M Q' M' hM hM' =>
  isCharacterSumOn_mono (h σ e Q' M' Q M hM' hM) fun _ _ g => ⟨⟨g.1, g.2.2, g.2.1⟩, rfl⟩

theorem hasCodimension_step (H : DefinabilityHypotheses ka C S T) (V : ∀ γ, P (Y.X γ).kb (Y.X γ).L) (η : Fin C.m → ζ) (hV : ∀ γ, ∀ x ∈ T, ¬ liesOverPlace₄ _ x (V γ))
    (hP : ∀ γ, IsPlaceOfPoint C _ (Y.ι γ) (V γ) (cv _ (Y.ι γ) ∘ a₀ γ ∘ η)) (h : IsCharacterSumInFamilies C T Y a₀ (c + 1) c' Φ) :
    IsCharacterSumInFamilies C T Y a₀ c c' fun γ A B => ∑ᶠ (N : AffineRingSubmodule (Y.X γ) T k) (_ : N ≤ A ∧ ix _ T N A = Nat.card (Y.X γ).kb ∧
      ∀ a : RegularFunctionsOff (Y.X γ) T, (V γ).1.valuation a.1 < 1 → ∀ v ∈ A, a • v ∈ N), Φ γ N B := by
  intro σ _ e Q M Q' M' hM hM'
  simp only [finsum_eq_if]
  refine hasCodimension_sum H (c + 1) _ (fun γ a N g hN => ?_) fun m R N hN => ?_
  · have := (ite_ne_right_iff.1 hN).1
    exact (hasCodimension_succ_iff (Y.ok γ) (hM.choose_spec.2.2 _ a (Y.ok γ) g.2.1) this.1).2 this.2.1
  have h1 := h _ (Sum.inl ∘ e) R N _ _ hN (isCodimensionFamily_comp hM' Sum.inl)
  obtain ⟨_, -, ⟨-, ⟨r, g, s, h2, -, h4⟩, h5⟩, h6⟩ := hM
  obtain ⟨_, -, ⟨-, ⟨r', g', s', h2', -, h4'⟩, h5'⟩, h6'⟩ := hN
  have d1 := definable_forall_fintype H fun i => h5 _ Sum.inl (fun X a => g' X a i) (h2' i)
  have d2 := definable_forall_fintype H fun i : Fin C.m × Fin r => h5' _ id
    (fun X a => (algebraMap K X.L (C.t i.1) - algebraMap _ X.L (a (Sum.inl (e (η i.1))))) • g X (a ∘ Sum.inl) i.2) fun j =>
      polyFamily_pc (polynomialFamily_mul H (polyFamily_padd H (polynomialFamily_aeval_smul 1 (C.t i.1)) (polynomialFamily_aeval_smul (MvPolynomial.X (Sum.inl (e (η i.1)))) (-1))) (polyFamily_rename (h2 i.2 j) Sum.inl))
        fun X a _ => by simp [Algebra.smul_def, sub_eq_add_neg]
  refine isCharacterSumOn_mono (isCharacterSumOn_ite H (definable_and H d1 d2) (isCharacterSumOn_mono h1 fun γ a g => ⟨g.1, rfl⟩)) fun γ a ⟨⟨q0, q, q'⟩, q''⟩ => ⟨⟨q0, q'', q'⟩, ?_⟩
  have hX := Y.ok γ
  have hp := valuation_coordinate_sub_lt_one (hP γ)
  rw [← q0] at hp
  refine hasCodimension_if ⟨fun ⟨u1, u2⟩ => ?_, fun ⟨u1, _, u3⟩ => ⟨fun i => ⟨q, u1 ?_⟩, fun i => ⟨q'', ?_⟩⟩⟩
  · have u3 : N _ a ≤ M _ (a ∘ Sum.inl) := by
      rw [(h4' _ a hX q'').1, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (u1 i).2
    refine ⟨u3, (hasCodimension_succ_iff hX (h6 _ _ hX q) u3).1 (h6' _ a hX q''), fun y hy => ?_⟩
    refine Submodule.mem_colon.1 (mem_ideal_of_coordinates_mem H hX (hV γ) hp ((N _ a).colon (M _ (a ∘ Sum.inl))) (fun i => Submodule.mem_colon.2 fun v hv => ?_) y hy)
    rw [(h4 _ _ hX q).1] at hv
    refine (Submodule.span_le (p := (N _ a).comap (LinearMap.lsmul _ _ _))).2 ?_ hv
    rintro _ ⟨j, rfl⟩
    exact (u2 (i, j)).2
  · rw [(h4' _ a hX q'').1]; exact Submodule.subset_span ⟨i, rfl⟩
  · refine u3 ⟨_, sub_mem (algebraMap_coord_mem_affineRing H hX i.1) (algebraMap_const_mem_ar _)⟩ (hp i.1) _ ?_
    rw [(h4 _ _ hX q).1]; exact Submodule.subset_span ⟨i.2, rfl⟩

theorem isCharacterSumInFamilies_cn (H : DefinabilityHypotheses ka C S T) {I : Type} (V : ∀ γ, I → P (Y.X γ).kb (Y.X γ).L) (η : I → Fin C.m → ζ) (hV : ∀ i γ, ∀ x ∈ T, ¬ liesOverPlace₄ _ x (V γ i))
    (hP : ∀ i γ, IsPlaceOfPoint C _ (Y.ι γ) (V γ i) (cv _ (Y.ι γ) ∘ a₀ γ ∘ η i)) (l : List I) (h : IsCharacterSumInFamilies C T Y a₀ (c + l.length) c' Φ) :
    IsCharacterSumInFamilies C T Y a₀ c c' fun γ A B => cn _ T (l.map (V γ)) A fun N => Φ γ N B := by
  induction l generalizing c with
  | nil => exact h
  | cons i l ih => exact hasCodimension_step H (fun γ => V γ i) (η i) (hV i) (hP i) (ih (by rwa [List.length_cons, add_comm l.length, ← add_assoc] at h))

theorem hasCodimension_top (H : DefinabilityHypotheses ka C S T) [Fintype ζ] (h : IsCharacterSumInFamilies C T Y a₀ c c Φ) :
    IsCharacterSumOn C Y ζ (fun γ a => a = a₀ γ) fun γ _ => ∑ᶠ (L : AffineRingSubmodule (Y.X γ) T k) (L' : AffineRingSubmodule (Y.X γ) T k) (_ : L ≤ M0 _ T k ∧ ix _ T L (M0 _ T k) = Nat.card (Y.X γ).kb ^ c ∧
      ∀ v : Fin k → (Y.X γ).L, (Y.X γ).θ ∘ v ∈ L' ↔ v ∈ L), Φ γ L L' := by
  simp only [finsum_eq_if]
  refine hasCodimension_sum H c _ (fun γ a N g hN => ?_) fun m Q M hM => hasCodimension_sum H c _ (fun γ a N g hN => ?_) fun m' R N hN => ?_
  · by_contra hn
    exact hN (finsum_eq_zero_of_forall_eq_zero fun L' => if_neg fun u => hn ⟨u.1, u.2.1⟩)
  · have u := (ite_ne_right_iff.1 hN).1
    exact ((twist_eq_iff_hasCodimension H.e0 (Y.ok γ) ⟨u.1, u.2.1⟩).1 u.2.2).1
  have h1 := h _ (Sum.inl ∘ Sum.inl) _ _ R N (isCodimensionFamily_comp hM Sum.inl) hN
  obtain ⟨_, -, ⟨-, ⟨r, g, s, h2, -, h4⟩, -⟩, h6⟩ := hM
  obtain ⟨_, -, ⟨-, -, h5'⟩, h6'⟩ := hN
  have d := definable_forall_fintype H fun i => h5' _ id (fun X a => X.θ ∘ g X (a ∘ Sum.inl) i) fun j =>
    ((H.k1 ka K C S T H.ok H.hT _ Unit).2.2.2 _ (polyFamily_rename (h2 i j) Sum.inl)).2.1
  refine isCharacterSumOn_mono (isCharacterSumOn_ite H d (isCharacterSumOn_mono h1 fun γ a g => ⟨g.1, rfl⟩)) fun γ a ⟨⟨q0, q⟩, q'⟩ => ⟨⟨q0, q, q'⟩, ?_⟩
  have hX := Y.ok γ
  have u := h6 _ _ hX q
  refine hasCodimension_if ⟨fun u1 => ⟨u.1, u.2, (twist_eq_iff_hasCodimension H.e0 hX u).2 ⟨h6' _ a hX q', ?_⟩⟩, fun u1 i => ⟨q', (u1.2.2 _).2 ?_⟩⟩
  · rw [(h4 _ _ hX q).1]; exact theta_comp_mem_of_mem_span H.e0 hX fun i => (u1 i).2
  · rw [(h4 _ _ hX q).1]; exact Submodule.subset_span ⟨i, rfl⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
