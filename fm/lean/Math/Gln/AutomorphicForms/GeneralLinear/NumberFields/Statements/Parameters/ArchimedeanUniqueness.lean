import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Varieties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Link
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂ IsUnramifiedCharacterData)
open GeneralLinearForms.Twisted (eW)
variable {K : Type} [Field K] [NumberField K] {α : Sys K} {A B : (K →+* ℂ) → ℂ → ℂ}

def Val (α : Sys K) (A : (K →+* ℂ) → ℂ → ℂ) : Prop := (∀ τ, Continuous (A τ)) ∧
  ∀ κ s, IsUnramifiedCharacterData κ s → ∃ L, HasIsobaricInfinitesimalCharacter₂ (inductionToRat (tw α κ)) L ∧ ∀ ζ, ∑ τ, ex (s τ) ζ * A τ ζ = tx (L (algebraMap ℚ ℂ)) ζ

theorem Val.unique (a : Val α A) (b : Val α B) : A = B := funext fun τ => by
  obtain ⟨σ, hσ, hκ⟩ := s_ExactTransfers_St_hkA K K
  refine Continuous.ext_on (s_ex.dense _ σ hσ) (a.1 τ) (b.1 τ) fun ζ hζ => sub_eq_zero.1 (vandermonde_moment_uniqueness.1 _ Finset.univ (fun x => ex (σ x) ζ) (fun x => A x ζ - B x ζ)
    (Function.Injective.injOn hζ) (fun j => ?_) τ (Finset.mem_univ τ))
  obtain ⟨κ, c, -⟩ := hκ j
  obtain ⟨L, l, x⟩ := a.2 κ _ c
  obtain ⟨L', l', y⟩ := b.2 κ _ c
  obtain rfl := (exact_transfers_aux_one ℚ).1 _ _ _ _ l l' .rfl
  have p (z) : ex (j * z) ζ = ex z ζ ^ j := by
    clear * -
    induction j with
    | zero => simp [ex]
    | succ j ih => rw [Nat.cast_succ, add_mul, s_ex.add_l, ih, one_mul, pow_succ]
  have := (x ζ).trans (y ζ).symm
  simp only [p] at this
  simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]

theorem cont (l : Multiset ℂ) : Continuous (tx l) := continuous_multiset_sum _ fun z _ => s_ex.cont z
theorem hasExponents_character {κ} {s : (K →+* ℂ) → ℂ} (c : IsUnramifiedCharacterData κ s) : HasIsobaricInfinitesimalCharacter₂ (ch κ) fun τ => {s τ} := by
  obtain ⟨θ, -, h1, h2⟩ := c
  obtain ⟨L, a, e⟩ := (exact_transfers_aux_one K).2.2.2.1 θ (ch κ) (.of_forall h1)
  rwa [funext fun τ => e τ _ (h2 τ)]

theorem Val.cusp {π : CuspidalRep K} (a : Val π.roots A) : A = fun τ => tx (π.exponents τ) := a.unique ⟨fun _ => cont _, fun κ s c => by
  obtain ⟨L, l, -⟩ := a.2 κ s c
  obtain ⟨θ, n, h1, -⟩ := id c
  obtain ⟨g, hg⟩ := twists_and_conjugates_twist K π.form θ n
  obtain ⟨π', e, -⟩ := Sato2.ofForm (a := tw π.roots κ) g ((Sato2.sat π).mono fun v h => hg v _ _ h (h1 v))
  have x := (exact_transfers_aux_one K).1 _ _ _ _ (Sato2.hl π') ((exact_transfers_aux_one K).2.2.2.2.2 _ _ _ _ (Sato2.hl π) c) e
  have sm := Proofs₂.ExactTransfers_hlI.sums s_Ra_adelesLocallyCompact numberFieldPlaces_aux_holds deepCharacters_dch_holds s_CayleyRelation_godementJacquetTestFunction euler_product_functions_far_right s_CayleyRelation_St_rel
    s_CayleyRelation_St_key s_CayleyRelation_St_sets s_WhittakerExponentBound_St_cL s_WhittakerExponentBound_St_cIv global_archimedean_vectors_aux_three
    s_RankinSelbergIntegrals_St_herm weak_induction_has_no_shift π'.form (tw π.roots κ) _ (((Sato2.sat π').and e).mono fun v h => h.2 ▸ h.1) (Form.inf π') L l
  rw [Fintype.sum_subsingleton _ (algebraMap ℚ ℂ), x] at sm
  refine ⟨L, l, fun ζ => ?_⟩
  rw [sm]
  refine .trans (Finset.sum_congr rfl fun τ _ => ?_) (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => ex z ζ)) _ _).symm
  show ex (s τ) ζ * tx (π.exponents τ) ζ = tx ((π.exponents τ).map (· + s τ)) ζ
  rw [tx, tx, Multiset.map_map, mul_comm, ← Multiset.sum_map_mul_right]
  simp only [Function.comp_def, s_ex.add_l]⟩

theorem tot (F : Frame4) {d : ℕ} (ρ : Param (F.sub K) d) (hρ : HasEig (F.Frob K) ρ α) :
    ∃ L, HasIsobaricInfinitesimalCharacter₂ (inductionToRat α) L ∧ ∀ ζ, inducedClassFunction (fun u => (ρ u).val.trace) (F.w ζ) = tx (L (algebraMap ℚ ℂ)) ζ := by
  have D := Descent.degs K
  have w := (GoodFieldModel.Name.ring F.toFrame2 K).ind α ((F.repIff K α).2 ⟨d, ρ, hρ⟩)
  obtain ⟨Y, hY⟩ := (Descent.was ℚ).toI _ w
  obtain ⟨L₀, hL₀, -⟩ := (exact_transfers_aux_one ℚ).2.2.1 Y _ hY
  refine ⟨L₀, hL₀, fun ζ => ?_⟩
  obtain ⟨e, σ, h1, h2⟩ := F.induced K d ρ α hρ
  simp only [← trace_eq_sum_roots_charpoly] at h1
  rw [← h1, rationalCharacterImplication_holds s_sh (s_cheb s_ex) F e σ _ _ (algebraMap ℚ ℂ) w hL₀ ?_ ζ]
  refine h2.mono fun p hp θ hθ w hw => ?_
  choose T _ hT using D.fib
  rw [trace_eq_sum_roots_charpoly]
  refine sum_eq_of_eulerFactor_eq fun x => ?_
  rw [hp θ hθ (T w) (fun v => (hT w v).trans (D.mem p w hw v).symm) x, inductionToRat_eq_sum_nthRoots hT, ← Multiset.coe_mapAddMonoidHom (fun z : ℂ => 1 - z * x), map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, (D.deg v).1]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => (prod_nthRoots ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1 z x).symm)

theorem frame (F : Frame4) {d : ℕ} (ρ : Param (F.sub K) d) (hρ : HasEig (F.Frob K) ρ α) : ∃ A, Val α A ∧ ∀ (g : F.Z) τ,
    (∀ (δ : Param (F.sub K) 1) κ l, HasEig (F.Frob K) δ (ch κ) → HasIsobaricInfinitesimalCharacter₂ (ch κ) l → ∀ ζ (x : F.sub K), x.val = g⁻¹ * F.w ζ * g → (δ x).val.trace = tx (l τ) ζ) →
    ∀ ζ (x : F.sub K), x.val = g⁻¹ * F.w ζ * g → (ρ x).val.trace = A τ ζ := by
  have := F.tg
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨b, hb⟩ := GoodFieldModel.s_name GoodFieldModel.s_member F K
  have chr {κ s} (c : IsUnramifiedCharacterData κ s) : ∃ δ : Param (F.sub K) 1, HasEig (F.Frob K) δ (ch κ) ∧ ∀ (g : F.Z) ζ (x : F.sub K), x.val = g⁻¹ * F.w ζ * g → (δ x).val.trace = ex (s (b g)) ζ := by
    obtain ⟨θ, -, h1, -⟩ := id c
    obtain ⟨χ, hχ⟩ := (s_chr K).idele κ ⟨θ, fun v _ => h1 v⟩
    obtain ⟨d, δ, hδ⟩ := (F.repIff K (ch κ)).1 (by rw [← funext hχ]; exact F.character K χ)
    obtain rfl : d = 1 := by
      obtain ⟨v, ⟨u, hu⟩, e⟩ := ((F.exK K).and hδ).exists
      rw [← uni_card (δ u), e u hu]; rfl
    exact ⟨δ, hδ, fun g ζ x e => by rw [trace_eq_sum_roots_charpoly, hb 1 δ _ _ (.ch κ) hδ (hasExponents_character c) g ζ x e]; simp⟩
  have := Fintype.ofEquiv _ b.symm
  have mem : ∀ g ζ, g⁻¹ * F.w ζ * g ∈ F.sub K := fun g ζ => by simpa only [inv_inv, Frame.w] using F.conj_mem K g⁻¹ (expUnit₃ ζ)
  let wH : F.Z ⧸ F.sub K → ℂ → F.sub K := fun x ζ => ⟨_, mem x.out ζ⟩
  refine ⟨fun τ ζ => (ρ (wH (b.symm τ) ζ)).val.trace, ⟨fun τ => (continuous_subtype_val.comp (ρ.continuous.comp
    (((continuous_const.mul (s_ex.w_cont F.toFrame)).mul continuous_const).subtype_mk _))).matrix_trace, fun κ s c => ?_⟩, fun g τ n ζ x hx => ?_⟩
  · obtain ⟨δ, hδ, v⟩ := chr c
    obtain ⟨ρ', h⟩ := name_twist ρ δ
    obtain ⟨L, l, t⟩ := tot (α := tw α κ) F ρ' ((hρ.and hδ).mono fun v ⟨p, r⟩ u hu => by
      rw [h, name_roots, p u hu, det_eq_prod_roots_charpoly, r u hu, ch, Multiset.prod_singleton, tw])
    refine ⟨L, l, fun ζ => ?_⟩
    rw [← t, inducedClassFunction, finsum_eq_sum_of_fintype, ← b.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := v x.out ζ (wH x ζ) rfl
    rw [QuotientGroup.out_eq'] at this
    beta_reduce
    rw [dite_eq_left (mem _ _), h, trace_smul, det_fin_one, b.symm_apply_apply, ← this, trace_fin_one]; rfl
  · obtain ⟨σ, hσ, hκ⟩ := s_ExactTransfers_St_hkA K K
    obtain ⟨κ, c, -⟩ := hκ 1
    simp only [Nat.cast_one, one_mul] at c
    obtain ⟨δ, hδ, v⟩ := chr c
    obtain rfl : b g = τ := hσ (s_ex.inj (funext fun ζ => (v g ζ ⟨_, mem g ζ⟩ rfl).symm.trans ((n δ κ _ hδ (hasExponents_character c) ζ _ rfl).trans (by simp [tx]))))
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (F.sub K) g
    have : wH g ζ = h⁻¹ * (x * h) := Subtype.ext (by
      simp only [wH, eh, Subgroup.coe_mul, Subgroup.coe_inv, hx]; group)
    beta_reduce
    rw [b.symm_apply_apply, this, map_mul, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel_right]

open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory in
theorem labels [Footing] {L : Lin} [GaussianFoundations.World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {ι} (hE : Equipped L) (hA : IsAbsolute N) (hι : FiniteCoverTheory.IsInfinite N ι) (Λ : Labels N K)
    {d : ℕ} (ρ : Param Λ.group d) (hρ : FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α) : ∃ A, Val α A ∧ ∀ (g : Z) τ,
    (∀ (δ : Param Λ.group 1) κ l, FiniteCoverTheory.Statement.HasEigenvalues Λ δ (ch κ) → HasIsobaricInfinitesimalCharacter₂ (ch κ) l → ∀ ζ (x : Λ.group), x.val = g⁻¹ * ι (eW ζ) * g → (δ x).val.trace = tx (l τ) ζ) →
    ∀ ζ (x : Λ.group), x.val = g⁻¹ * ι (eW ζ) * g → (ρ x).val.trace = A τ ζ := by
  obtain ⟨M, rfl⟩ := I.exists_family hE hA hι Λ
  exact frame (Descent.frame4 Footing.core hE hA M hι.choose_spec.1 hι.choose_spec.2) ρ hρ

open GaussianVarieties BettiHodgeNumbers in
theorem Val.variety [Footing] {X : Variety K} {β j} (c : X.Counts β) (l : j ≤ 2 * X.d) (a : Val (Variety.normalised β j) A) : A = fun τ => tx (GeneralLinearForms.DeRham.exponents (coneAt X.S τ) j) := by
  obtain ⟨_, s, lab, par⟩ := varietiesParameterHodge
  obtain ⟨e, he, nm⟩ := GoodField₂.Variety.names s lab
  funext τ ζ
  obtain ⟨i, rfl⟩ := End.exists_emb e τ
  obtain ⟨-, T, ρ, ex, ca⟩ := par K i _ _ _ (Var.smooth X) β c j l
  obtain ⟨⟨Λ, mem, ev⟩, res, -⟩ := lab K i
  obtain ⟨ρ', c', eq⟩ := res T Λ.group _ ρ _ mem ca
  obtain ⟨B, b, k⟩ := labels s.equipped s.absolute s.infinite Λ ρ' ((ev _ ρ' _).1 c')
  obtain rfl := a.unique b
  let u : Λ.group := ⟨s.g * s.ι (eW ζ) * s.g⁻¹, FiniteCoverTheory.Join.conj_mem Λ.isOpen (s.ι.comp FiniteCoverTheory.toWeil) s.g (expUnit₃ ζ)⟩
  obtain ⟨m, eq⟩ := eq u
  obtain ⟨u', x, y⟩ := ex ζ
  rw [← k s.g⁻¹ _ (fun δ κ l h hl ζ w e => by
    obtain ⟨w', x, y⟩ := nm K i _ _ δ _ l (.ch κ) ((ev _ δ _).2 h) hl ζ
    rw [← y, Subtype.ext (x.trans (by rw [e, inv_inv]) : w'.1 = w.1)]) ζ u (by rw [inv_inv]), eq, ← Subtype.ext (a1 := u') (a2 := ⟨_, m⟩) x, y]
  obtain rfl | rfl := he
  · rfl
  · rw [RingHom.comp_assoc, End.cone_conj, (GeneralLinearForms.DeRham.s_forms _ _ j fun h => h.1 rfl).2.2.2]

end GeneralLinearForms.MainStatements₂.Params
