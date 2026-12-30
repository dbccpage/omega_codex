import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {c : ℝ}
theorem good (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) {τ : Cusp F (Fin n)} (h : Triv c τ) (u) : (τ.loc u).Good :=
  ((cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) F n c s.μ s.D s.hD hn hc).2.2.2.2.2.2.1 τ h u).1.1
def IsIwahoriParameterMultiset {u : Pl F} (ρ : Rp (GLv (Fin n) u)) (M : Multiset (Fin n → ℂ)) : Prop := (∀ α ∈ M, ∀ k, α k ≠ 0) ∧
  trR (mv n u) ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u n) 1) = (((mv n u).real (AutomorphicRepresentationsGL.Iw u n) * M.card : ℝ) : ℂ) ∧
  (∀ a : Fin n → ℤ, StrictAnti a → trR (mv n u) ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u n) (SymplecticTransfer.tμ n u a)) = (mv n u).real (AutomorphicRepresentationsGL.Iw u n) *
    (SymplecticTransfer.qv u : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * a i) * chS M a) ∧
  (∀ α, HeckeM ρ α → IsUnlinkedParameter (SymplecticTransfer.qv u) α → α ∈ M) ∧ ∀ α ∈ M, IsUnlinkedParameter (SymplecticTransfer.qv u) α → HeckeM ρ α
def MM {u : Pl F} (ρ : Rp (GLv (Fin n) u)) : Multiset (Fin n → ℂ) := if h : ∃ M, IsIwahoriParameterMultiset ρ M then h.choose else 0
theorem iwahoriParameterMultiset_spec (hn : 0 < n) {u : Pl F} {ρ : Rp (GLv (Fin n) u)} (g : ρ.Good) : IsIwahoriParameterMultiset ρ (MM ρ) := by
  have : ∃ M, IsIwahoriParameterMultiset ρ M := by
    obtain ⟨M, a, b, c, d, e⟩ := iwahoriDoubleCosetTrace_of_smoothOperatorCalculus operatorDatum F u n (mv n u) hn ρ g
    refine ⟨M, fun α h k => ?_, ?_, c, fun α x y => ?_, e⟩
    · obtain ⟨z, hz, -⟩ := a α h
      rw [hz]; simp [(SymplecticTransfer.residueCard_pos₃ u).ne']
    · rw [(((operatorDatum _ (mv n u) lGrp_GLv).2 ρ g.1).2.2.2.2.2 (adm_gl g)).2.2 _ (coI u).1 (coI u).2, b]; simp
    · rw [d α x y]; exact Multiset.mem_map.2 ⟨1, by simp, rfl⟩
  rw [MM, dif_pos this]; exact this.choose_spec
theorem vol_pos (u : Pl F) : 0 < (mv n u).real (AutomorphicRepresentationsGL.Iw u n) :=
  ENNReal.toReal_pos ((coI u).1.measure_pos _ ⟨1, Subgroup.one_mem _⟩).ne' (coI u).2.measure_lt_top.ne
theorem iwahoriSubgroup_le_integralGL (u : Pl F) : AutomorphicRepresentationsGL.Iw u n ≤ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := fun g h =>
  (((iwahoriBruhat F u n (SymplecticTransfer.unif _) (SymplecticTransfer.norm_unif _)).2.2.1 g).1 h).1
variable {T N : Finset (Pl F)} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}
theorem fT_apply_self (z) : fT J v t z v = t.f z := Function.update_self ..
theorem fT_apply_of_ne (z) {u} (h : u ≠ v) : fT J v t z u = doubleCosetIndicator₄ (J u.1) 1 := Function.update_of_ne h ..
theorem lcc_fT (hn : 0 < n) (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) (z u) : IsLocallyConstantCompactSupport₂ (fT J v t z u) := by
  by_cases h : u = v
  · subst h; rw [fT_apply_self]; exact (((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.1 z).1
  · rw [fT_apply_of_ne z h]; exact doubleCoset_locConstCompact (co _) _
theorem cuspLoc_fT (hn : 0 < n) (z) : CuspLoc (fT J v t z v) := by
  rw [fT_apply_self]; exact (((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.1 z).2.1
theorem opR_fT_eq_smul_opR_fT_zero (hn : 0 < n) (ρ : ∀ u : T, Rp (GLv (Fin n) u.1)) (g : (ρ v).Good) {l} (hl : t.In (ρ v) l) (z u) :
    opR (mv n _) (ρ u) (fT J v t z u) = (if u = v then l ^ z else 1) • opR (mv n _) (ρ u) (fT J v t 0 u) := by
  by_cases h : u = v
  · subst h; rw [fT_apply_self, fT_apply_self, if_pos rfl]
    exact ((((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.2 _ g).2 l hl).2.2.2.2.1 z
  · rw [fT_apply_of_ne z h, fT_apply_of_ne 0 h, if_neg h, one_smul]
theorem opR_fT_eq_zero_of_not_exists (hn : 0 < n) {ρ : Rp (GLv (Fin n) v.1)} (g : ρ.Good) (hl : ¬ ∃ l, t.In ρ l) (z) :
    opR (mv n _) ρ (fT J v t z v) = 0 := by
  rw [fT_apply_self]; exact (((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.2 _ g).1.resolve_left hl z
def PlacesOutside (N S : Finset (Pl F)) : Finset N := Finset.univ.filter fun u => u.1 ∉ S
theorem mem_placesOutside {S : Finset (Pl F)} {u : N} : u ∈ PlacesOutside N S ↔ u.1 ∉ S := by simp [PlacesOutside]
def IsAdmissibleLocalChoice {N : Type} {G : N → Type} [∀ u, Group (G u)] [∀ u, TopologicalSpace (G u)] [∀ u, MeasurableSpace (G u)]
    (E : Finset N) (I : ∀ u, Subgroup (G u)) (f₀ f : ∀ u, G u → ℂ) : Prop :=
  (∀ u, IsLocallyConstantCompactSupport₂ (f u)) ∧ (∀ u ∉ E, f u = f₀ u) ∧ ∀ u ∈ E, BiInv (I u) (f u)
theorem spectral_side_base_field (hS : ProductOperatorOnCuspForm) (hF : FinitenessAtFixedLevel) (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) {S : Finset (Pl F)} (sub : S ⊆ T ∪ N)
    (dj : Disjoint T N) (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) (K : ∀ u ∉ S, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n))
    (ty : ∀ ρ' l', t.In ρ' l' → Fixes ρ' (J v)) {τ : Cusp F (Fin n)} (hτ : Triv c τ) (fix : ∀ u, Fixes (τ.loc u) (J u))
    {l₀} (hl : t.In (τ.loc v) l₀) {h A : ArchimedeanGL₄ F n → ℂ} {lam : ℂ} (hh : TensorTestFunction.T4 (mI F n) h) (l0 : lam ≠ 0) (hA : TensorTestFunction.T4 (mI F n) A)
    (HF : Cusp F (Fin n) → Prop) (H0 : HF τ)
    (H1 : ∀ τ', Triv c τ' → HF τ' → (∀ u : T, u ≠ v → IsIsomorphicRep (τ.loc u.1) (τ'.loc u.1)) ∧ s.Eig τ' archimedeanInclusion (mI F n) h lam)
    (pos : ∀ (J' : ∀ u : Pl F, Subgroup (GLv (Fin n) u)), (∀ u, IsCompactOpenSubgroup₄ (J u) ∧ IsCompactOpenSubgroup₄ (J' u)) →
      ∀ (τ' : Cusp F (Fin n)) (x : ℂ), Triv c τ' → HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N) A
      (fF J v t 0 fun u : N => doubleCosetIndicator₄ (J' u.1) 1)) * s.p τ') x →
      0 ≤ x.re ∧ x.im = 0 ∧ (τ' = τ → (∃ l, t.In (τ.loc v.1) l) → (∀ u ∈ T, u ≠ v.1 → Fixes (τ.loc u) (J u)) →
      (∀ u ∈ N, Fixes (τ.loc u) (J' u)) → (∀ u ∉ T ∪ N, (τ.loc u).Sph) → x ≠ 0)) :
    ∃ (g : Finset (Cusp F (Fin n))) (l a : Cusp F (Fin n) → ℂ), τ ∈ g ∧ a τ ≠ 0 ∧
      (∀ τ' ∈ g, Triv c τ' ∧ HF τ' ∧ t.In (τ'.loc v) (l τ') ∧ (∀ u, ¬ (u ∈ N ∧ u ∉ S) → Fixes (τ'.loc u) (J u)) ∧
        ((∀ u ∈ PlacesOutside N S, MM (τ'.loc u.1) ≠ 0) → 0 ≤ (a τ').re ∧ (a τ').im = 0) ∧
        ∀ z f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
          HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f)) * s.p τ')
            (l τ' ^ z * (a τ' * ∏ u ∈ PlacesOutside N S, trR (mv n _) (τ'.loc u.1) (f u)))) ∧
      ∀ τ' ∉ g, Triv c τ' → HF τ' → ∀ z f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
        ∀ y ∈ s.Z τ', s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f)) y = 0 := by
  let J' : ∀ u : Pl F, Subgroup (GLv (Fin n) u) := fun u => if u ∈ N ∧ u ∉ S then AutomorphicRepresentationsGL.Iw u n else J u
  have j1 : ∀ u, u ∈ N ∧ u ∉ S → J' u = AutomorphicRepresentationsGL.Iw u n := fun u h => if_pos h
  have j2 : ∀ u, ¬ (u ∈ N ∧ u ∉ S) → J' u = J u := fun u h => if_neg h
  have co' : ∀ u, IsCompactOpenSubgroup₄ (J' u) := fun u => by
    by_cases h : u ∈ N ∧ u ∉ S
    exacts [j1 u h ▸ coI u, j2 u h ▸ co u]
  have fix' : ∀ u, Fixes (τ.loc u) (J' u) := fun u => by
    by_cases h : u ∈ N ∧ u ∉ S
    exacts [j1 u h ▸ fix_le (iwahoriSubgroup_le_integralGL u) (K u h.2 ▸ fix u), j2 u h ▸ fix u]
  have hw : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  have fin : {τ' | Triv c τ' ∧ HF τ' ∧ (∃ l, t.In (τ'.loc v) l) ∧ ∀ u, Fixes (τ'.loc u) (J' u)}.Finite :=
    (hF F n c s hn hc h lam J' hh l0 co' (by
      filter_upwards [(T ∪ N).eventually_cofinite_notMem] with u hu
      rw [j2 u fun x => hu (Finset.mem_union_right _ x.1), K u fun x => hu (sub x)])).subset
      fun τ' x => ⟨x.1, (H1 τ' x.1 x.2.1).2, x.2.2.2⟩
  have cf : IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) fun u : N => doubleCosetIndicator₄ (J' u.1) 1 :=
    ⟨fun u => doubleCoset_locConstCompact (co' _) _, fun u h => by beta_reduce; rw [j2 _ fun x => h (mem_placesOutside.2 x.2)],
      fun u h => by beta_reduce; rw [j1 _ ⟨u.2, mem_placesOutside.1 h⟩]; exact doubleCosetIndicator_biInvariant _⟩
  have key : ∀ τ', ∃ l a : ℂ, Triv c τ' → (∃ l, t.In (τ'.loc v) l) → t.In (τ'.loc v) l ∧
      ∀ z f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
        HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f)) * s.p τ')
          (l ^ z * (a * ∏ u ∈ PlacesOutside N S, trR (mv n _) (τ'.loc u.1) (f u))) := fun τ' => by
    by_cases x : Triv c τ' ∧ ∃ l, t.In (τ'.loc v) l
    swap
    · exact ⟨0, 0, fun a b => (x ⟨a, b⟩).elim⟩
    obtain ⟨x, l, hl⟩ := x
    obtain ⟨a, ha⟩ := term s hS hn hc (wF T N) hw hA (PlacesOutside N S) (fF J v t) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun u => doubleCosetIndicator₄ (J u.1) 1) (fun z u => lcc_fT hn co z u) 0 ⟨v, cuspLoc_fT hn 0⟩ 1 (fun _ _ _ _ _ => Commute.one_left _) x
      (fun z u => if u = v then l ^ z else 1) fun z u => opR_fT_eq_smul_opR_fT_zero hn (fun u => τ'.loc u.1) (good s hn hc x _) hl z u
    refine ⟨l, a, fun _ _ => ⟨hl, fun z f hf => ?_⟩⟩
    have := ha z f hf.1 hf.2.1 hf.2.2
    rwa [one_mul, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)] at this
  choose l a k using key
  refine ⟨fin.toFinset, l, a, fin.mem_toFinset.2 ⟨hτ, H0, ⟨_, hl⟩, fix'⟩, fun e => ?_, fun τ' x => ?_,
    fun τ' x tr hf z f cf' => ?_⟩
  · refine (pos J' (fun u => ⟨co u, co' u⟩) τ _ hτ ((k τ hτ ⟨_, hl⟩).2 0 _ cf)).2.2 rfl ⟨_, hl⟩ (fun u _ _ => fix u)
      (fun u _ => fix' u) (fun u hu => ?_) (by simp [e])
    have := fix u
    rwa [K u fun x => hu (sub x)] at this
  · obtain ⟨x1, x2, x3, x4⟩ := fin.mem_toFinset.1 x
    refine ⟨x1, x2, (k τ' x1 x3).1, fun u hu => j2 u hu ▸ x4 u, fun hM => ?_, (k τ' x1 x3).2⟩
    have := pos J' (fun u => ⟨co u, co' u⟩) τ' _ x1 ((k τ' x1 x3).2 0 _ cf)
    rw [Finset.prod_congr rfl (g := fun u => (((mv n u.1).real (AutomorphicRepresentationsGL.Iw u.1 n) * (MM (τ'.loc u.1)).card : ℝ) : ℂ))
      fun u hu => by rw [j1 _ ⟨u.2, mem_placesOutside.1 hu⟩]; exact (iwahoriParameterMultiset_spec hn (good s hn hc x1 _)).2.1, ← Complex.ofReal_prod] at this
    have p : 0 < ∏ u ∈ PlacesOutside N S, (mv n u.1).real (AutomorphicRepresentationsGL.Iw u.1 n) * (MM (τ'.loc u.1)).card := Finset.prod_pos fun u hu =>
      mul_pos (vol_pos _) (by exact_mod_cast Multiset.card_pos.2 (hM u hu))
    simp only [zpow_zero, one_mul, Complex.re_mul_ofReal, Complex.im_mul_ofReal] at this
    exact ⟨nonneg_of_mul_nonneg_left this.1 p, (mul_eq_zero.1 this.2.1).resolve_right p.ne'⟩
  · have g := good s hn hc tr
    refine (((hS F n c s hn hc _ _ A hw hA).2 τ' tr).1 _ ?_ ?_)
    · rintro (u | u)
      exacts [lcc_fT hn co z u, cf'.1 u]
    by_cases x3 : ∃ l, t.In (τ'.loc v) l
    swap
    · exact .inl ⟨.inl v, opR_fT_eq_zero_of_not_exists hn (g _) x3 z⟩
    obtain ⟨u, hu⟩ := not_forall.1 fun y => x (fin.mem_toFinset.2 ⟨tr, hf, x3, y⟩)
    by_cases hN : u ∈ N
    · refine .inl ⟨.inr ⟨u, hN⟩, op_zero lGrp_GLv _ (g _) (cf'.1 ⟨u, hN⟩) ?_ hu⟩
      show BiInv _ (f ⟨u, hN⟩)
      by_cases y : u ∈ S
      · rw [cf'.2.1 _ fun x => mem_placesOutside.1 x y, j2 u fun x => x.2 y]; exact doubleCosetIndicator_biInvariant _
      · rw [j1 u ⟨hN, y⟩]; exact cf'.2.2 _ (mem_placesOutside.2 y)
    rw [j2 u fun x => hN x.1] at hu
    by_cases hT : u ∈ T
    · refine (hu ?_).elim
      by_cases y : (⟨u, hT⟩ : T) = v
      · subst y; exact ty _ _ x3.choose_spec
      · exact fix_iso ((H1 τ' tr hf).1 _ y) (fix u)
    · refine .inr ⟨u, ?_, by rwa [K u fun x => by simpa [hT, hN] using sub x] at hu⟩
      rintro ⟨a | a, rfl⟩
      exacts [hT a.2, hN a.2]
end
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {m n : ℕ} {σ : L ≃ₐ[F] L} {c : ℝ}
  {T N : Finset (Pl F)} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}
theorem fixes_map_of_fixes_pullback {u : Pl F} {w : Pl L} {ρ : Rp (GLv (Fin n) w)} {ι : Fv F u ≃+* Fv L w} {U} (h : Fixes (pb ρ ι) U) :
    Fixes ρ (U.map (GeneralLinearGroup.map ι.toRingHom)) := by
  obtain ⟨y, y0, hy⟩ := h
  exact ⟨y, y0, by rintro _ ⟨k, hk, rfl⟩; exact hy k hk⟩
theorem spectral_side_extension_field (hS : ProductOperatorOnCuspForm) (lt : LocalFieldTransport₂) (s : L2Setting L n c) (hn : 0 < n) (hc : 0 < c) (b : BaseChangeDecomposition σ m n T N) {S : Finset (Pl F)}
    (sub : S ⊆ T ∪ N) (ns : ∀ u ∈ N, ¬ Splits L u) {ρ Φ V} (lv : Lev σ m ρ t S J Φ V)
    (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hw : Function.Injective (placesAboveIndexed b)) (rg : ∀ x, x ∈ Set.range (placesAboveIndexed b) ↔ x ∈ b.SL) (I : s.π.E →L[ℂ] s.π.E)
    (hI : ∀ u ∈ PlacesOutside N S, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw (b.w u) n) h → Commute I (s.Ov (b.w u) h))
    {A : ArchimedeanGL₄ L n → ℂ} (hA : TensorTestFunction.T4 (mI L n) A) (HL : Cusp L (Fin n) → Prop)
    (H1 : ∀ P, Triv c P → HL P → ∀ k (u : T), u ≠ v → IsIsomorphicRep (ρ u.1) (pb (P.loc (b.wT u k)) (b.ιT u k)))
    (hF : ∀ U : ∀ w : Pl L, Subgroup (GLv (Fin n) w), (∀ w, IsCompactOpenSubgroup₄ (U w)) → (∀ᶠ w in cofinite, U w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) →
      {P | Triv c P ∧ HL P ∧ ∀ w, Fixes (P.loc w) (U w)}.Finite) :
    ∃ (g : Finset (Cusp L (Fin n))) (l : Cusp L (Fin n) → Fin (m + 1) → ℂ) (a : Cusp L (Fin n) → ℂ),
      (∀ P ∈ g, Triv c P ∧ HL P ∧ (∀ k, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) (l P k)) ∧
        (∀ x, (¬ ∃ u ∈ PlacesOutside N S, x = b.w u) → Fixes (P.loc x) (V x)) ∧
        ∀ κ f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => Φ u.1 (b.w u)) f →
          HasTr (s.p P * (I * s.R (ProductTestFunction₃ (placesAboveIndexed b) A (fL b J v t κ f))) * s.p P)
            ((∏ k, l P k ^ κ k) * (a P * ∏ u ∈ PlacesOutside N S, trR (mv n _) (P.loc (b.w u)) (f u)))) ∧
      ∀ P ∉ g, Triv c P → HL P → ∀ κ f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => Φ u.1 (b.w u)) f →
        ∀ y ∈ s.Z P, s.R (ProductTestFunction₃ (placesAboveIndexed b) A (fL b J v t κ f)) y = 0 := by
  let V' : ∀ x : Pl L, Subgroup (GLv (Fin n) x) := fun x => if ∃ u ∈ PlacesOutside N S, x = b.w u then AutomorphicRepresentationsGL.Iw x n else V x
  have j1 : ∀ x, (∃ u ∈ PlacesOutside N S, x = b.w u) → V' x = AutomorphicRepresentationsGL.Iw x n := fun u h => if_pos h
  have j2 : ∀ x, (¬ ∃ u ∈ PlacesOutside N S, x = b.w u) → V' x = V x := fun u h => if_neg h
  have co' : ∀ x, IsCompactOpenSubgroup₄ (V' x) := fun x => by
    by_cases h : ∃ u ∈ PlacesOutside N S, x = b.w u
    exacts [j1 x h ▸ coI x, j2 x h ▸ lv.coV x]
  have out : ∀ x ∉ Set.range (placesAboveIndexed b), V' x = SymplecticTransfer.IntegralGLSubgroup x (Fin n) := fun x hx => by
    obtain ⟨u, ι, e⟩ := l1 x
    rw [j2 x fun ⟨u, _, e⟩ => hx ⟨.inr u, e.symm⟩]
    exact lv.LevelEqIntegralSubgroup u (fun y => hx ((rg x).2 ((b.SL_iff u x ι e).2 (sub y)))) x ι e
  have LT := fun u k => lt F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1
  have fin : {P | Triv c P ∧ HL P ∧ (∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l) ∧
      ∀ x, Fixes (P.loc x) (V' x)}.Finite :=
    (hF V' co' (by
      filter_upwards [(Set.finite_range (placesAboveIndexed b)).eventually_cofinite_notMem] with x hx using out x hx)).subset
      fun P x => ⟨x.1, x.2.1, x.2.2.2⟩
  have lc : ∀ z u k, IsLocallyConstantCompactSupport₂ (pf (b.ιT u k) (fT J v t z u)) := fun z u k => ((LT u k).1 _).1 (lcc_fT hn lv.co z u)
  have key : ∀ P, ∃ (l : Fin (m + 1) → ℂ) (a : ℂ), Triv c P → (∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l) →
      (∀ k, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) (l k)) ∧
      ∀ κ f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => Φ u.1 (b.w u)) f →
          HasTr (s.p P * (I * s.R (ProductTestFunction₃ (placesAboveIndexed b) A (fL b J v t κ f))) * s.p P)
            ((∏ k, l k ^ κ k) * (a * ∏ u ∈ PlacesOutside N S, trR (mv n _) (P.loc (b.w u)) (f u))) := fun P => by
    by_cases x : Triv c P ∧ ∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l
    swap
    · exact ⟨0, 0, fun a b => (x ⟨a, b⟩).elim⟩
    obtain ⟨x, y⟩ := x
    choose l hl using y
    obtain ⟨a, ha⟩ := term s hS hn hc (placesAboveIndexed b) hw hA (PlacesOutside N S) (fL b J v t) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun u => Φ u.1 (b.w u)) (fun κ p => lc _ _ _) 0
      ⟨(0, v), ((LT v 0).1 _).2 (lcc_fT hn lv.co 0 v) (cuspLoc_fT hn 0)⟩ I hI x
      (fun κ p => if p.2 = v then l p.1 ^ κ p.1 else 1) fun κ p => by
        obtain ⟨-, r, hr⟩ := (LT p.2 p.1).2.2.2 _ (good s hn hc x _)
        refine (hr _ (lcc_fT hn lv.co _ _)).trans ?_
        rw [opR_fT_eq_smul_opR_fT_zero hn (fun u => pb (P.loc (b.wT u p.1)) (b.ιT u p.1)) ((LT v p.1).2.2.2 _ (good s hn hc x _)).1 (hl p.1),
          smul_comm, ← hr _ (lcc_fT hn lv.co _ _)]
        rfl
    refine ⟨l, a, fun _ _ => ⟨hl, fun κ f hf => ?_⟩⟩
    have := ha κ f hf.1 hf.2.1 hf.2.2
    rw [Fintype.prod_prod_type] at this
    simp only [Finset.prod_ite_eq', if_pos (Finset.mem_univ _)] at this
    exact this
  choose l a ky using key
  refine ⟨fin.toFinset, l, a, fun P x => ?_, fun P x tr hf κ f cf' => ?_⟩
  · obtain ⟨x1, x2, x3, x4⟩ := fin.mem_toFinset.1 x
    exact ⟨x1, x2, (ky P x1 x3).1, fun u hu => j2 u hu ▸ x4 u, (ky P x1 x3).2⟩
  · have g := good s hn hc tr
    refine (((hS L n c s hn hc _ _ A hw hA).2 P tr).1 _ ?_ ?_)
    · rintro (p | u)
      exacts [lc _ _ _, cf'.1 u]
    by_cases x3 : ∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l
    swap
    · obtain ⟨k, hk⟩ := not_forall.1 x3
      obtain ⟨g', r, hr⟩ := (LT v k).2.2.2 _ (g _)
      exact .inl ⟨.inl (k, v), (hr _ (lcc_fT hn lv.co _ _)).trans (by rw [opR_fT_eq_zero_of_not_exists hn g' hk, smul_zero]; rfl)⟩
    obtain ⟨x, hx⟩ := not_forall.1 fun y => x (fin.mem_toFinset.2 ⟨tr, hf, x3, y⟩)
    by_cases hr : x ∈ Set.range (placesAboveIndexed b)
    swap
    · exact .inr ⟨x, hr, by rwa [out x hr] at hx⟩
    obtain ⟨⟨k, u⟩ | u, rfl⟩ := hr
    · refine (hx ?_).elim
      rw [j2 _ fun ⟨u', _, e⟩ => Sum.inl_ne_inr (hw (a₂ := .inr u') e)]
      show Fixes _ (V (b.wT u k))
      rw [lv.sp u.1 _ (b.ιT u k) (b.ιT_ext u k).1 (b.ιT_ext u k).2.1]
      refine fixes_map_of_fixes_pullback ?_
      by_cases y : u = v
      · subst y; exact lv.ty _ _ (x3 k).choose_spec
      · exact fix_iso (H1 P tr hf k u y) (lv.fix u)
    · refine .inl ⟨.inr u, op_zero lGrp_GLv _ (g _) (cf'.1 u) ?_ hx⟩
      show BiInv (V' (b.w u)) (f u)
      by_cases y : u ∈ PlacesOutside N S
      · rw [j1 _ ⟨u, y, rfl⟩]; exact cf'.2.2 _ y
      · rw [cf'.2.1 _ y, j2 (b.w u) fun ⟨u', h', e⟩ => y (Sum.inr_injective (hw (a₁ := .inr u) (a₂ := .inr u') e) ▸ h')]
        exact lv.bi u.1 (not_not.1 fun z => y (mem_placesOutside.2 z)) (ns _ u.2) _ _ (b.le_ext u)
end
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {n : ℕ}
theorem characterSum_mul_eq_map_pow (M : Multiset (Fin n → ℂ)) (d : ℕ) (a : Fin n → ℤ) :
    chS M (fun i => d * a i) = chS (M.map fun α i => α i ^ d) a := by
  simp only [chS, Multiset.map_map, Function.comp, _root_.zpow_mul, zpow_natCast]
theorem q_pow {u : Pl F} {w : Pl L} {d : ℕ} (h : SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d) (a : Fin n → ℤ) :
    (SymplecticTransfer.qv u : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * ((d : ℤ) * a i : ℤ)) = (SymplecticTransfer.qv w : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * a i) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'), ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ u).le,
    ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ w).le, h, Real.log_pow]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring
theorem isUnlinkedParameter_of_pow_eq {q : ℝ} (q0 : 0 < q) {α β : Fin n → ℂ} (h : ∀ i j, ‖α i‖ < q * ‖α j‖) {d : ℕ}
    (e : ∀ i, β i ^ (d + 1) = α i ^ (d + 1)) : IsUnlinkedParameter q β := fun i j x => by
  have : ∀ i, ‖β i‖ = ‖α i‖ := fun i => (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) d.succ_ne_zero).1 (by
    rw [← norm_pow, e, norm_pow])
  have y := h i j
  rw [← this, ← this, x, norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le] at y
  exact y.ne rfl
theorem isUnlinkedParameter_pow {q : ℝ} (q0 : 0 < q) {α : Fin n → ℂ} (h : ∀ i j, ‖α i‖ < q * ‖α j‖) (d : ℕ) :
    IsUnlinkedParameter (q ^ (d + 1)) fun i => α i ^ (d + 1) :=
  isUnlinkedParameter_of_pow_eq (d := 0) (pow_pos q0 _) (fun i j => by
    rw [norm_pow, norm_pow, ← mul_pow]; exact pow_lt_pow_left₀ (h i j) (norm_nonneg _) d.succ_ne_zero) fun _ => rfl
theorem ex_sd (K : Type) [Field K] [NumberField K] (hn : 0 < n) {c : ℝ} (hc : 0 < c) : Nonempty (L2Setting K n c) := by
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (GA K (Fin n))) := Soft.isTwoSidedHaarMeasure_adelicGL _
  obtain ⟨D, hD⟩ := ((soft K n).fd hn c hc Measure.haar inferInstance).1
  exact ⟨⟨Measure.haar, D, hD⟩⟩
end
theorem step (lf : LF) (d1 : BaseChangeDescentAtOne) (el : Elem) (hS : ProductOperatorOnCuspForm) (hF : FinitenessAtFixedLevel) (hP : BaseFieldPositivity) (hB : UpperFieldSpectralFiniteness) (hA : ArchimedeanTestFunctions₂) (lt : LocalFieldTransport₂)
    (hD : PlacesAndIwahoriCommutation) (hT : TranslatedTraceIdentity) (hX : SeparationAndCuspidalExpansion) : TraceIdentityForChoice := by
  intro F L _ _ _ _ _ _ _ σ m n pr fr ord hn c τ v t l S α hc hτ hl hv hα
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨sF⟩ := ex_sd F hn hc'
  obtain ⟨sL⟩ := ex_sd L hn hc
  obtain ⟨I, hI, -⟩ := twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds _ _ sL.μ sL.D (AdelicUnipotentRadicals L n) sL.hD (((soft L n).fd hn c hc sL.μ inferInstance).2 _ sL.hD)
    ((soft L n).disc hn c hc) _ ((soft L n).aut hn c hc sL.μ inferInstance σ.toRingEquiv)
  obtain ⟨l1, l2, l3, -, l5, l6⟩ := lf F L σ m n pr fr ord hn
  obtain ⟨h, lam, hh, l0, eg, pos⟩ := hP F n _ sF hn hc' τ hτ
  obtain ⟨J, Φ, V, lv⟩ := lev d1 lt hn σ l1 l2 l3 l6 τ.loc (good sF hn hc' hτ) t hl S hv fun u x => (hα u x).2.1.1
  obtain ⟨a1, a2⟩ := hA F L σ m n pr fr ord hn h hh
  have hB := fun U => hB F L σ m n pr fr ord hn c sF sL I hc hI h lam U hh l0
  refine ⟨_, _, hF F n _ sF hn hc' h lam J hh l0 lv.co (by
    filter_upwards [S.eventually_cofinite_notMem] with u hu using lv.K u hu), hB V lv.coV lv.ae,
    fun _ x => x.1, fun _ x => x.1, fun T N hv' b sub sp ns => ?_⟩
  have ok : Ok L T N := ⟨sp, ns, fun u x => (hα u fun y => x (sub y)).1⟩
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u x y => ns u y (sp u x)
  obtain ⟨hw, rg, hθ, cm⟩ := hD F L σ m n pr fr ord hn c sF sL I hc hI T N b ok
  obtain ⟨HF, HL, H0, H1, H2, H3⟩ := hX F L σ m n pr fr ord hn c sF sL I hc hI T N b ⟨v, hv'⟩ τ ok hτ
  obtain ⟨C, C0, tri⟩ := hT F L σ m n pr fr ord hn c sF sL I hc hI T N b ⟨v, hv'⟩ t J h ok lv.co hh
  have ih : Integrable h (mI F n) := (hh.cc (soft F n)).1.integrable_of_hasCompactSupport (hh.cc (soft F n)).2
  obtain ⟨gF, lF, aF, f1, f2, f3, f4⟩ := spectral_side_base_field (v := ⟨v, hv'⟩) (t := t) hS hF sF hn hc' sub dj lv.co lv.K lv.ty hτ lv.fix hl
    hh l0 a1 HF H0 (fun τ' x y => ⟨(H1 τ' x y).1, (H1 τ' x y).2 h lam ih eg⟩)
    fun J' x => pos m T N ⟨v, hv'⟩ t J J' dj x
  obtain ⟨gL, lL, aL, g3, g4⟩ := spectral_side_extension_field (v := ⟨v, hv'⟩) (t := t) hS lt sL hn hc b sub ns lv l1 hw rg (cl I)
    (fun u x => cm u (hα _ (mem_placesOutside.1 x)).1) (a2 T N b) HL (fun P x y k => (H2 P x y k).1) fun U x y =>
      (hB U x y).subset fun P z => ⟨z.1, ⟨T, N, b, fun k => (H2 P z.1 z.2.1 k).2 h lam ih eg⟩, z.2.2⟩
  have qq : ∀ u ∈ PlacesOutside N S, SymplecticTransfer.qv (b.w u) = SymplecticTransfer.qv u.1 ^ (m + 1) := fun u x => by
    rw [l5 _ _ _ (b.le_ext u) (hα _ (mem_placesOutside.1 x)).1, if_neg (ns _ u.2)]
  let β : N → Fin n → ℂ := fun u i => α u.1 i ^ (m + 1)
  let ML : Cusp L (Fin n) → N → Multiset (Fin n → ℂ) := fun P u => MM (P.loc (b.w u))
  let MF : Cusp F (Fin n) → N → Multiset (Fin n → ℂ) := fun P u => (MM (P.loc u.1)).map fun α i => α i ^ (m + 1)
  have gdF := fun τ' x u => iwahoriParameterMultiset_spec hn (good sF hn hc' (f3 τ' x).1 u)
  have gdL := fun P x u => iwahoriParameterMultiset_spec hn (good sL hn hc (g3 P x).1 u)
  have main : ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n →
      ∑ P ∈ gL, ((∏ k, lL P k ^ κ k) * aL P) * ∏ u ∈ PlacesOutside N S, ((ML P u).count (β u) : ℂ) =
      ∑ P ∈ gF, (C * (lF P ^ (∑ k, κ k) * aF P)) * ∏ u ∈ PlacesOutside N S, ((MF P u).count (β u) : ℂ) := fun κ cop => by
    refine cone2 _ _ _ _ _ _ _ (fun P x u => (gdL P x _).1) (fun P x u γ y k => ?_) (fun a ha => ?_) β
    · obtain ⟨δ, z, rfl⟩ := Multiset.mem_map.1 y
      exact pow_ne_zero _ ((gdF P x _).1 δ z k)
    let φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ := fun u =>
      if u ∈ PlacesOutside N S then doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw _ n) (SymplecticTransfer.tμ n _ (a u)) else Φ u.1 (b.w u)
    let f : ∀ u : N, GLv (Fin n) u.1 → ℂ := fun u =>
      if u ∈ PlacesOutside N S then doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw _ n) (SymplecticTransfer.tμ n _ fun i => (m + 1 : ℕ) * a u i) else doubleCosetIndicator₄ (J u.1) 1
    let r : N → ℂ := fun u => if u ∈ PlacesOutside N S then
      ((mv n (b.w u)).real (AutomorphicRepresentationsGL.Iw (b.w u) n) / (mv n u.1).real (AutomorphicRepresentationsGL.Iw u.1 n) : ℝ) else 1
    have cφ : IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => Φ u.1 (b.w u)) φ :=
      ⟨fun u => by by_cases x : u ∈ PlacesOutside N S <;> simp only [φ, x, if_true, if_false]; exacts [doubleCoset_locConstCompact (coI _) _, lv.lcc _ _],
        fun u x => if_neg x, fun u x => by simp only [φ, x, if_true]; exact doubleCosetIndicator_biInvariant _⟩
    have cf : IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f :=
      ⟨fun u => by
        by_cases x : u ∈ PlacesOutside N S <;> simp only [f, x, if_true, if_false]; exacts [doubleCoset_locConstCompact (coI _) _, doubleCoset_locConstCompact (lv.co _) _],
        fun u x => if_neg x, fun u x => by simp only [f, x, if_true]; exact doubleCosetIndicator_biInvariant _⟩
    have id := H3 _ _ _ gF gL _ _ (tri κ φ f r cop fun u => ⟨cφ.1 u, cf.1 u, by
        by_cases x : u ∈ PlacesOutside N S <;> simp only [φ, f, r, x, if_true, if_false]
        · exact (el F L _ _ _ (b.le u) n _ _ hn m.succ_pos inferInstance inferInstance (qq u x)).2 _ (ha u)
        · exact lv.mt _ (not_not.1 fun z => x (mem_placesOutside.2 z)) (ns _ u.2) _ _ (b.le_ext u) (hθ u)⟩)
      (fun P x => ⟨(f3 P x).1, (f3 P x).2.1, (f3 P x).2.2.2.2.2 _ f cf⟩) (fun P x y z => f4 P x y z _ f cf)
      (fun P x => ⟨(g3 P x).1, (g3 P x).2.1, (g3 P x).2.2.2.2 κ φ cφ⟩) (fun P x y z => g4 P x y z _ φ cφ)
    let ω : N → ℂ := fun u => (mv n (b.w u)).real (AutomorphicRepresentationsGL.Iw (b.w u) n) * (SymplecticTransfer.qv (b.w u) : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * a u i)
    have ω0 : ∏ u ∈ PlacesOutside N S, ω u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ =>
      mul_ne_zero (by exact_mod_cast (vol_pos _).ne') (by simp [(SymplecticTransfer.residueCard_pos₃ _).ne'])
    have rr : ∏ u, r u = ∏ u ∈ PlacesOutside N S, r u :=
      (Finset.prod_subset (Finset.subset_univ _) fun u _ x => if_neg x).symm
    refine mul_left_cancel₀ ω0 ?_
    rw [rr] at id
    simp only [Finset.mul_sum] at id ⊢
    refine (Finset.sum_congr rfl fun P x => ?_).trans (id.trans (Finset.sum_congr rfl fun P x => ?_))
    · rw [Finset.prod_congr rfl (g := fun u => ω u * chS (ML P u) (a u)) (f := fun u => trR _ _ (φ u)) fun u y => by
        simp only [φ, y, if_true]; exact (gdL P x _).2.2.1 _ (ha u), Finset.prod_mul_distrib (f := ω)]
      ring
    · have : (∏ u ∈ PlacesOutside N S, r u) * ∏ u ∈ PlacesOutside N S, trR (mv n u.1) (P.loc u.1) (f u) =
          (∏ u ∈ PlacesOutside N S, ω u) * ∏ u ∈ PlacesOutside N S, chS (MF P u) (a u) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u y => ?_
        simp only [f, r, y, if_true, ω, MF]
        rw [(gdF P x _).2.2.1 _ (fun i j z => mul_lt_mul_of_pos_left (ha u z) (by positivity)), characterSum_mul_eq_map_pow, q_pow (qq u y)]
        have : ((mv n u.1).real (AutomorphicRepresentationsGL.Iw u.1 n) : ℂ) ≠ 0 := by exact_mod_cast (vol_pos _).ne'
        push_cast; field_simp
      linear_combination C * lF P ^ (∑ k, κ k) * aF P * this
  have cF : ∀ P ∈ gF, ∏ u ∈ PlacesOutside N S, (MF P u).count (β u) ≠ 0 → ∀ u ∈ PlacesOutside N S, MM (P.loc u.1) ≠ 0 ∧
      ∃ γ, HeckeM (P.loc u.1) γ ∧ ∀ i, γ i ^ (m + 1) = α u.1 i ^ (m + 1) := fun P x y u hu => by
    obtain ⟨γ, z, e⟩ := Multiset.mem_map.1 (Multiset.count_ne_zero.1 (Finset.prod_ne_zero_iff.1 y u hu))
    exact ⟨fun h => by simp [h] at z, γ, (gdF P x _).2.2.2.2 γ z (isUnlinkedParameter_of_pow_eq (SymplecticTransfer.residueCard_pos₃ _) (hα _ (mem_placesOutside.1 hu)).2.2
      (congrFun e)), congrFun e⟩
  have cL : ∀ P ∈ gL, ∏ u ∈ PlacesOutside N S, (ML P u).count (β u) ≠ 0 → ∀ u ∈ PlacesOutside N S, HeckeM (P.loc (b.w u)) (β u) :=
    fun P x y u hu => (gdL P x _).2.2.2.2 _ (Multiset.count_ne_zero.1 (Finset.prod_ne_zero_iff.1 y u hu)) (by
      rw [qq u hu]; exact isUnlinkedParameter_pow (SymplecticTransfer.residueCard_pos₃ _) (hα _ (mem_placesOutside.1 hu)).2.2 m)
  have t0 : ∏ u ∈ PlacesOutside N S, (MF τ u).count (β u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu =>
    Multiset.count_ne_zero.2 (Multiset.mem_map.2 ⟨α u.1, (gdF τ f1 _).2.2.2.1 _ (hα _ (mem_placesOutside.1 hu)).2.1
      (isUnlinkedParameter_of_pow_eq (d := 0) (SymplecticTransfer.residueCard_pos₃ _) (hα _ (mem_placesOutside.1 hu)).2.2 fun _ => rfl), rfl⟩)
  have re := fun P x y => (f3 P x).2.2.2.2.1 fun u hu => (cF P x y u hu).1
  refine ⟨gF.filter fun P => ∏ u ∈ PlacesOutside N S, (MF P u).count (β u) ≠ 0, gL.filter fun P => ∏ u ∈ PlacesOutside N S, (ML P u).count (β u) ≠ 0,
    fun P => (aF P).re * (∏ u ∈ PlacesOutside N S, (MF P u).count (β u) : ℕ), lF,
    fun P => aL P * (∏ u ∈ PlacesOutside N S, (ML P u).count (β u) : ℕ), lL, C, C0, Finset.mem_filter.2 ⟨f1, t0⟩,
    mul_pos ((re τ f1 t0).1.lt_of_ne fun e => f2 (Complex.ext e.symm (re τ f1 t0).2)) (by positivity),
    fun P x => ?_, fun P x => ?_, fun κ cop => ?_⟩
  · obtain ⟨x, y⟩ := Finset.mem_filter.1 x
    obtain ⟨b1, b2, b3, b4, -⟩ := f3 P x
    refine ⟨⟨b1, (H1 P b1 b2).2 h lam ih eg, fun u => ?_⟩, mul_nonneg (re P x y).1 (by positivity), b3,
      fun u hu ne => (H1 P b1 b2).1 ⟨u, hu⟩ fun e => ne (congrArg Subtype.val e),
      fun u hu hs => (cF P x y ⟨u, hu⟩ (mem_placesOutside.2 hs)).2⟩
    by_cases z : u ∈ N ∧ u ∉ S
    · rw [lv.K u z.2]; exact (cF P x y ⟨u, z.1⟩ (mem_placesOutside.2 z.2)).2.choose_spec.1.1
    · exact b4 u z
  · obtain ⟨x, y⟩ := Finset.mem_filter.1 x
    obtain ⟨b1, b2, b3, b4, -⟩ := g3 P x
    refine ⟨⟨b1, ⟨T, N, b, fun k => (H2 P b1 b2 k).2 h lam ih eg⟩, fun w => ?_⟩, b3,
      fun u k ne => (H2 P b1 b2 k).1 u fun e => ne (congrArg Subtype.val e), fun u hs => cL P x y u (mem_placesOutside.2 hs)⟩
    by_cases z : ∃ u ∈ PlacesOutside N S, w = b.w u
    · obtain ⟨u, hu, rfl⟩ := z
      rw [lv.LevelEqIntegralSubgroup _ (mem_placesOutside.1 hu) _ _ (b.le_ext u)]; exact (cL P x y u hu).1
    · exact b4 w z
  · rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun P x => ?_).trans ((main κ cop).trans (Finset.sum_congr rfl fun P x => ?_))
    · rw [← Nat.cast_prod]
      split_ifs with y
      · ring
      · rw [not_not.1 y]; simp
    · rw [← Nat.cast_prod]
      split_ifs with y
      · have : aF P = (aF P).re := Complex.ext rfl (by simpa using (re P x y).2)
        push_cast; rw [← this]; ring
      · rw [not_not.1 y]; simp
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
theorem i1_of (hS : ProductOperatorOnCuspForm) (hF : FinitenessAtFixedLevel) (hP : BaseFieldPositivity) (hB : UpperFieldSpectralFiniteness) (hA : ArchimedeanTestFunctions₂) (lt : LocalFieldTransport₂) (hD : PlacesAndIwahoriCommutation) (hT : TranslatedTraceIdentity) (hX : SeparationAndCuspidalExpansion)
    (hE : SpectralComparisonConclusion) : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → CuspidalModelComparison → LF → BaseChangeDescentAtOne → Elem → WeakBaseChangeFibres → PrimeCyclicExtensionProperties → I1 :=
  fun a b c d e f g h i => hE a b c d e h i (step e f g hS hF hP hB hA lt hD hT hX)
end SimpleTraceFormula.SpectralComparison
end
end
