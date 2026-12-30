import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsIntoGraded

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
section
variable {L L' : Type*} [RkLat L] [RkLat L'] {f : LengthPreservingMonotoneMap L L'}
theorem le_of_map_le_map_of_inf (h : f.Inf) {x y} (l : f.f x ≤ f.f y) : x ≤ y := inf_eq_left.1 (inj_of_inf h (by rw [h, inf_eq_left.2 l]))
theorem valuation_dist_map_eq (h : f.Inf) (x y) : ValLat.d1 (f.f x) (f.f y) = ValLat.d1 x y := by
  simp only [ValLat.d1_eq, ValLat.rel, ← h _ _, f.hv]
theorem fil_of_range (h : f.Inf) {x : Fil L'} (r : ∀ c, ∃ w, f.f w = x.step c) : ∃ y, x = f.fil y := by
  choose w e using r
  have an : Antitone w := fun _ _ l => le_of_map_le_map_of_inf h (by rw [e, e]; exact x.anti l)
  have v : ∀ c, val (w c) = val (x.step c) := fun c => by rw [← e, f.hv]
  refine ⟨⟨w, an, fun a => inj_of_inf h ?_, top_unique (le_of_map_le_map_of_inf h ?_), RkLat.eq_bot_of_val ?_, ?_, ?_⟩, Fil.ext (funext fun c => (e c).symm)⟩
  · rw [map_biInf f.f.monotone f.hv an]; simp only [e]; exact x.left a
  · rw [f.ht, ← x.top]; exact iSup_le fun a => (e a).ge.trans (f.f.monotone (le_iSup w a))
  · rw [← f.hv, ← RkLat.val_bot (L := L'), ← x.bot]; exact val_mono (le_iInf fun a => (f.f.monotone (iInf_le w a)).trans (e a).le)
  · simpa only [v] using x.sqPos
  · simpa only [v, mass_eq f] using x.sqNeg
theorem fil_rat {x y : Fil L} (h : ∀ q : ℚ, x.step q = y.step q) : x = y := by
  have k : ∀ {x y : Fil L}, (∀ q : ℚ, x.step q = y.step q) → x ≤ y := fun {x y} h c => by
    rw [y.left]
    refine le_iInf₂ fun a l => ?_
    obtain ⟨q, l₁, l₂⟩ := exists_rat_btwn (Set.mem_Iio.1 l)
    exact ((x.anti l₂.le).trans (h q).le).trans (y.anti l₁.le)
  exact le_antisymm (k h) (k fun q => (h q).symm)
end
theorem near_fixed {𝒰 : Ultrafilter ℕ} {T Γ : ℕ → Type} [∀ j, RkLat (T j)] [∀ j, Group (Γ j)] (m : ∀ j, AbcFoundations.mass (T j) ≤ 1) (V : ∀ j, Γ j → LengthPreservingMonotoneMap (T j) (T j))
    (i : ∀ j g, (V j g).Inf) (o : ∀ j x, (V j 1).f x = x) (mu : ∀ j g g' x, (V j (g * g')).f x = (V j g).f ((V j g').f x)) (s : ∀ j, T j)
    (h : ∀ g : ∀ j, Γ j, Tendsto (fun j => ValLat.d1 ((V j (g j)).f (s j)) (s j)) 𝒰 (𝓝 0)) :
    ∃ p : ∀ j, T j, Tendsto (fun j => ValLat.d1 (p j) (s j)) 𝒰 (𝓝 0) ∧ ∀ j g, (V j g).f (p j) = p j := by
  obtain ⟨N, _, ⟨U⟩⟩ := RkLat.exists_ultra 𝒰 T 1 m
  have ex : ∀ j, ∃ p, (∀ g, (V j g).fil p = p) ∧ dist p (.ind (s j)) ≤ ⨆ g, dist ((V j g).fil (.ind (s j))) (.ind (s j)) := fun j => by
    letI : MulAction (Γ j) (Fil (T j)) :=
      { smul := fun g => (V j g).fil
        one_smul := fun x => Fil.ext (funext fun _ => o j _)
        mul_smul := fun g g' x => Fil.ext (funext fun _ => mu j _ _ _) }
    haveI : IsIsometricSMul (Γ j) (Fil (T j)) := ⟨fun g => (LengthPreservingMonotoneMap.iso (i j g)).1⟩
    refine Hadamard.exists_fixed (G := Γ j) _ _ fun g => le_ciSup (f := fun g : Γ j => dist (g • Fil.ind (s j)) (.ind (s j)))
      ⟨dist (Fil.ind (s j)) 0 + dist 0 (Fil.ind (s j)), Set.forall_mem_range.2 fun g => ?_⟩ g
    have z : g • (0 : Fil (T j)) = 0 := Fil.mapVal_zero _ (V j g).hv (V j g).ht
    refine (dist_triangle _ 0 _).trans (add_le_add (le_of_eq ?_) le_rfl)
    conv_lhs => rw [← z, _root_.dist_smul]
  choose p hp hd using ex
  have i := U.lim_ind s
  have nr : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), dist (p j) (.ind (s j)) ≤ ε := fun ε e =>
    (worst (Q := fun j g => dist ((V j g).fil (.ind (s j))) (.ind (s j)) < ε) fun g => by
      have a := ultraproductMap_lim U U (fun j => V j (g j)) i.1
      refine (U.tendsto_dist a.1 i.1).eventually_lt_const ?_
      rw [← a.2, i.2, show LengthPreservingMonotoneMap.fil _ (Fil.ind (U.cls s)) = .ind (U.cls s) from Fil.ext (funext fun a => ?_), dist_self]
      · exact e
      rw [LengthPreservingMonotoneMap.fil_step, Fil.ind_step]; split_ifs
      exacts [LengthPreservingMonotoneMap.ht _, (ultraproductMap_class _ _ _ _).trans (eq_of_d1 (tendsto_nhds_unique (U.tendsto_d1 _ _) (h g))),
        RkLat.eq_bot_of_val ((LengthPreservingMonotoneMap.hv _ _).trans RkLat.val_bot).le]).mono fun j a => (hd j).trans (ciSup_le fun g => (a g).le)
  have u : Fil.UniformlySquareIntegrable 𝒰 p := .of_near fun ε e => ⟨_, i.1, nr ε e⟩
  have e : U.lim p = .ind (U.cls s) := (eq_of_forall_dist_le fun ε e => le_of_tendsto (U.tendsto_dist u i.1) (nr ε e)).trans i.2
  refine ⟨fun j => (p j).step (1 / 2), ?_, fun j g => congrArg (Fil.step · (1 / 2)) (hp j g)⟩
  have := U.tendsto_d1 (fun j => (p j).step (1 / 2)) s
  rwa [show U.cls (fun j => (p j).step (1 / 2)) = U.cls s from le_antisymm ?_ ?_, d1_self] at this
  · have := U.lim_step u (1 / 2)
    rw [e, Fil.ind_step, if_neg (by norm_num), if_pos (by norm_num)] at this
    exact this ▸ le_iInf₂ fun a l => lim_anti _ p (le_of_lt l)
  · have := U.lim_step u 1
    rw [e, Fil.ind_step, if_neg (by norm_num), if_pos le_rfl] at this
    exact this ▸ iInf₂_le (1 / 2 : ℝ) (by norm_num : (1 / 2 : ℝ) < 1)
section
variable {k ι κ μ ν ν' ν'' : Type} [CommRing k] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ν'] {M : FiniteLengthSystem.{0} k}
def blE (q' : ν') (θ : Matrix κ ι k) (q : ν) : Matrix (κ × ν') (ι × ν) k := fun y x => if y.2 = q' ∧ x.2 = q then θ y.1 x.1 else 0
def prB (q : ν) (s : M.Sub (ι × ν)) : M.Sub ι := s.map (sel k fun a => (a, q))
theorem le_pi_blockProjection (s : M.Sub (ι × ν)) : s ≤ Sub.pi fun q => prB q s := fun x h => Sub.mem_pi.2 fun _ => Sub.mem_map_selection_iff.2 ⟨x, h, rfl⟩
theorem pi_iSup_map_le_of_blockElementary {s : M.Sub (ι × ν)} {s' : M.Sub (κ × ν')} {I : ν' → Type} {θ : ∀ q', I q' → Matrix κ ι k} {q : ∀ q', I q' → ν}
    (h : ∀ q' i, s.map (blE q' (θ q' i) (q q' i)) ≤ s') : (Sub.pi fun q' => (⨆ i, (prB (q q' i) s).map (θ q' i) : M.Sub κ)) ≤ s' := by
  refine (Sub.map_one _).ge.trans (pi_map_le fun q' => ?_)
  rw [FiniteLengthSystem.map_iSup]
  refine iSup_le fun i => le_trans (le_of_eq ?_) (h q' i)
  rw [prB, Sub.map_map, Sub.map_map]; congr 1
  ext ⟨a', u'⟩ ⟨a, u⟩
  by_cases e : u' = q' <;> by_cases e' : u = q q' i <;> simp [mul_apply, one_apply, blE, sel, e, e', eq_comm (a := q q' i)]
omit [Fintype ι] [Fintype ν] in
theorem blockElementary_mul (q'' : ν'') (θ' : Matrix μ κ k) (p q' : ν') (θ : Matrix κ ι k) (q : ν) :
    blE q'' θ' p * blE q' θ q = if p = q' then blE q'' (θ' * θ) q else 0 := by
  ext y x
  by_cases e : p = q' <;> by_cases e₁ : y.2 = q'' <;> by_cases e₂ : x.2 = q <;> simp [mul_apply, blE, Fintype.sum_prod_type, e, e₁, e₂, Ne.symm]
end
namespace UltrafilterModuleSystem
variable {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' : ExponentialSizeIndexSets b} {j : ℕ} {𝒱 : RenamingMatrixPairSets R G κ ι} {x : S.X ι} {y : S.X κ}
theorem Into.conj {ι' κ' : ExponentialSizeIndexSets b} (g g' : ∀ j, G j) {θ : Mat R ι ι'} {θ' : Mat R κ' κ} {x} (q : S.AsymptoticMatrixCondition θ) (q' : S.AsymptoticMatrixCondition θ') (h : S.Into 𝒱 (S.op θ (S.ren g x)) y) :
    S.Into (fun j => (fun p => (g' j * p.1 * g j, θ' j * p.2 * θ j)) '' 𝒱 j) x (S.op θ' (S.ren g' y)) := into_iff.2 fun c => by
  obtain ⟨s, s', e, e', r⟩ := (into_iff.1 h c).eq
  obtain ⟨t, f⟩ := (S.U ι').surj (x.step c)
  let u := fun j => t j ⊓ S.e.symm (rnR (S.a j) (g j)⁻¹ ((S.e (s j)).comap (θ j)))
  have k : ∀ j, S.mp (θ j) ((S.rnV _ j (g j)).f (u j)) = S.mp (θ j) ((S.rnV _ j (g j)).f (t j)) ⊓ s j := fun j => S.ext' (by
    simp only [u, S.e_mp, S.e_rn, OrderIso.map_inf, OrderIso.apply_symm_apply, Hom.app_inf, Act.app_inv, Sub.map_inf_comap])
  refine ⟨u, _, ?_, (S.op_step q' _ (S.step_rename_eq_class g' y e').symm).ge, r.mono fun j a _ ⟨p, m, i⟩ => ?_⟩
  · refine le_of_map_le_map_of_inf (ultraproductMap_inf (S.U _) (S.U _) _ fun j => S.rn_inf (g j)) (le_of_map_le_map_of_inf (S.op_inf θ q) ?_)
    have w := S.op_step q _ (S.step_rename_eq_class g x f).symm
    rw [← f, ultraproductMap_class, ultraproductMap_class, S.op_cls', S.op_cls', funext k]
    exact (le_inf le_rfl (w.symm.trans e.symm).le).trans_eq (InfHomClass.map_inf (S.U _).cls _ _).symm
  · have l := S.e.monotone ((k j).le.trans inf_le_right)
    rw [S.e_mp, S.e_rn] at l
    rw [← i, S.e_mp, S.e_rn, ← Sub.map_map, ← Sub.map_map, rnR, (S.a j).mul, (S.a j).mul, ← Hom.app_map _ (θ j), ← Hom.app_map _ p.2, ← Hom.app_map _ (θ j)]
    exact Sub.map_mono _ (Hom.mono _ (le_trans (Sub.map_mono p.2 (Hom.mono _ l)) (a p m)))
theorem cpN_inf : (um (S.U ι) (S.U _) fun j => S.cpV ι ν j ((1 : Rg G ν) j)).Inf := ultraproductMap_inf _ _ _ fun _ => S.copy_inf₂ _
theorem in_blE {𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))} {c} {s s'} (p : (S.cp (ν := ν) 1 x).step c ≤ (S.U _).cls s)
    (p' : (S.U _).cls s' ≤ (S.cp (ν := ν') 1 y).step c) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ θ ∈ 𝒜 j, ∀ q' q, (S.e (s j)).map (blE q' θ q) ≤ S.e (s' j)) :
    S.AllMembersMapInto (RenamingMatrixPairSets.of 𝒜) (x.step c) (y.step c) := by
  refine ⟨fun j => S.e.symm (⨆ q, prB q (S.e (s j))), fun j => S.e.symm (⨆ i : 𝒜 j × ν.ι j, (prB i.2 (S.e (s j))).map i.1.1),
    le_of_map_le_map_of_inf cpN_inf (p.trans ?_), le_of_map_le_map_of_inf cpN_inf (le_trans ?_ p'), .of_forall fun j p m => ?_⟩
  · rw [ultraproductMap_class]
    exact S.cls_le (.of_forall fun j => by
      rw [S.embed_copies_one_eq_pi, OrderIso.apply_symm_apply]; exact (le_pi_blockProjection _).trans (Sub.pi_mono fun q => le_iSup (fun q => prB q (S.e (s j))) q))
  · rw [ultraproductMap_class]
    exact S.cls_le (h.mono fun j a => by rw [S.embed_copies_one_eq_pi, OrderIso.apply_symm_apply]; exact pi_iSup_map_le_of_blockElementary fun q' i => a _ i.1.2 _ _)
  · rw [m.1, rnR, (S.a j).one, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, FiniteLengthSystem.map_iSup]
    exact iSup_le fun q => le_iSup_of_le (⟨p.2, m.2⟩, q) le_rfl
theorem Into.into_of_tensor {𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))} (h : S.Into ((RenamingMatrixPairSets.of 𝒜).tn (ν := ν) (ν' := ν') 1 1) (S.cp 1 x) (S.cp 1 y)) :
    S.Into (RenamingMatrixPairSets.of 𝒜) x y := into_iff.2 fun c => by
  obtain ⟨s, s', p, p', r⟩ := into_iff.1 h c
  refine in_blE p p' (r.mono fun j a θ m q' q => (congrArg (Sub.map _) ((S.a j).one _ _)).ge.trans (a (1, blE q' θ q) ⟨rfl, fun u' u => ?_⟩))
  by_cases e : u' = q' ∧ u = q
  · exact Submodule.subset_span ⟨by simp, by simp only [blE, e, and_self, if_true]; exact m⟩
  · simp only [blE, e, if_false]; exact (Submodule.span (R j) _).zero_mem
theorem fix_rep (Γ : ∀ j, Subgroup (G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ))
    (h : ∀ γ : ∀ j, Γ j, S.op (fun j => (γ j).1.2.1) (S.ren (fun j => (γ j).1.1) x) = x) (c) :
    ∃ s, (S.U ι).cls s = x.step c ∧ ∀ j, ∀ γ ∈ Γ j, (rnR (S.a j) γ.1 (S.e (s j))).map γ.2.1 = S.e (s j) := by
  obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
  have hv : ∀ j (u : (Matrix (ι.ι j) (ι.ι j) (R j))ˣ) (z : S.T ι j), val (S.mp u.1 z) = val z := fun j u z => by
    have := length_map_le₆ (M := S.M j) u⁻¹.1 ((S.e z).map u.1)
    rw [Sub.map_map, u.inv_mul, Sub.map_one] at this
    rw [S.val_e, S.val_e, S.e_mp, this.antisymm (length_map_le₆ _ _)]
  obtain ⟨p, t, f⟩ := near_fixed (𝒰 := b.U) (Γ := fun j => Γ j) (fun _ => S.mass_T.le)
    (fun j γ => LengthPreservingMonotoneMap.comp ⟨S.mp γ.1.2.1, hv j _, RkLat.eq_top_of_val (hv j _ _).ge⟩ (S.rnV ι j γ.1.1))
    (fun j γ u v => (congrArg (S.mp γ.1.2.1) (S.rn_inf _ u v)).trans
      (inf_of_sup (e := ⟨S.mp γ.1.2.1, hv j _, RkLat.eq_top_of_val (hv j _ _).ge⟩) (S.mp_sup _) _ _))
    (fun j z => S.ext' ((S.e_mp _ _).trans ((Sub.map_one _).trans ((S.e_rn _ _).trans ((S.a j).one _ _)))))
    (fun j γ γ' z => S.ext' (by
      change S.e (S.mp (γ.1.2.1 * γ'.1.2.1) ((S.rnV ι j (γ.1.1 * γ'.1.1)).f z)) = S.e (S.mp _ (LengthPreservingMonotoneMap.f _ (S.mp _ (LengthPreservingMonotoneMap.f _ z))))
      simp only [S.e_mp, S.e_rn, Hom.app_map, Sub.map_map, (S.a j).mul])) s fun γ => by
      have := (S.U ι).tendsto_d1 (fun j => S.mp (γ j).1.2.1 ((S.rnV ι j (γ j).1.1).f (s j))) s
      rwa [← S.op_step (AsymptoticMatrixCondition.left (.refl _) (.of_forall fun j => ⟨_, (γ j).1.2.inv_mul⟩)) _ (S.step_rename_eq_class _ x e).symm, h, e, d1_self] at this
  refine ⟨p, (eq_of_d1 (tendsto_nhds_unique ((S.U ι).tendsto_d1 _ _) t)).trans e, fun j γ m => ?_⟩
  rw [rnR, ← S.e_rn, ← S.e_mp]; exact congrArg S.e (f j ⟨γ, m⟩)
end UltrafilterModuleSystem

end JetModuleSystems
