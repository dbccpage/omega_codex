import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CompactSupportClasses.Tits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison.YZeroResP4
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Ch.Cut
open Module (finrank)
variable {K : Type} [Field K] {N : ℕ}

theorem stdSub_eq (j : ℕ) : stdSub K N j = ArtinSoluble.X.Z4.Tits.flag K N j := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨k, hk, rfl⟩; exact ArtinSoluble.X.Z4.Tits.single_mem hk
  · rw [pi_eq_sum_univ' x]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k.1 < j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · have e : x k = 0 := hx k (not_lt.1 hk)
      rw [e, zero_smul]; exact Submodule.zero_mem _

theorem rk_std {j : ℕ} (h : j ≤ N) : finrank K (stdSub K N j) = j := by
  rw [stdSub_eq]; exact ArtinSoluble.X.Z4.Tits.rank_flag h

theorem std_mono {i j : ℕ} (h : i ≤ j) : stdSub K N i ≤ stdSub K N j := by
  rw [stdSub_eq, stdSub_eq]; exact ArtinSoluble.X.Z4.Tits.flag_mono h

theorem move_mul (g h : GeneralLinearOver K N) (F : CoordSubspace K N) : CoordSubspace.move (g * h) F = CoordSubspace.move g (CoordSubspace.move h F) := by
  change Submodule.map (g * h).val.mulVecLin F = Submodule.map g.val.mulVecLin (Submodule.map h.val.mulVecLin F)
  rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp]

theorem move_one (F : CoordSubspace K N) : CoordSubspace.move (1 : GeneralLinearOver K N) F = F := by
  change Submodule.map (1 : GeneralLinearOver K N).val.mulVecLin F = F
  rw [Units.val_one, Matrix.mulVecLin_one, Submodule.map_id]

theorem move_inv {γ : GeneralLinearOver K N} {E F : CoordSubspace K N} (h : CoordSubspace.move γ E = F) : CoordSubspace.move γ⁻¹ F = E := by
  rw [← h, ← move_mul, inv_mul_cancel, move_one]

theorem rk_move (γ : GeneralLinearOver K N) (F : CoordSubspace K N) : finrank K (CoordSubspace.move γ F) = finrank K F :=
  ((Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv.finrank_map_eq F)

theorem keeps_of_move {j : ℕ} {γ : GeneralLinearOver K N} (h : CoordSubspace.move γ (stdSub K N j) = stdSub K N j) :
    ArtinSoluble.X.Z4.Tits.Keeps j γ := fun v hv => by
  rw [← stdSub_eq] at hv ⊢
  exact h.le ⟨v, hv, rfl⟩

theorem tri_of_keeps {j : ℕ} {γ : GeneralLinearOver K N} (h : ArtinSoluble.X.Z4.Tits.Keeps j γ) :
    (γ : Matrix (Fin N) (Fin N) K).BlockTriangular fun x => decide (j ≤ x.1) := by
  intro r c hlt
  obtain ⟨a, b⟩ := Bool.lt_iff.1 hlt
  exact ArtinSoluble.X.Z4.Tits.keeps_iff.1 h r c (of_decide_eq_true b) (not_le.1 (of_decide_eq_false a))

theorem mem_standardParabolic_of_move_eq {σ : Finset ℕ} {γ : GeneralLinearOver K N} (h : ∀ j ∈ σ, CoordSubspace.move γ (stdSub K N j) = stdSub K N j) :
    γ ∈ AutomorphicCohomology.standardParabolic K N σ := by
  simp only [AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf]
  exact fun j hj => ⟨tri_of_keeps (keeps_of_move (h j hj)), tri_of_keeps (keeps_of_move (move_inv (h j hj)))⟩

theorem move_of_mem {σ : Finset ℕ} {γ : GeneralLinearOver K N} (h : γ ∈ AutomorphicCohomology.standardParabolic K N σ) {j : ℕ} (hj : j ∈ σ) :
    CoordSubspace.move γ (stdSub K N j) = stdSub K N j := by
  simp only [AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf] at h
  have k : ArtinSoluble.X.Z4.Tits.Keeps j γ := ArtinSoluble.X.Z4.Tits.keeps_iff.2 fun r c a b =>
    (h j hj).1 (Bool.lt_iff.2 ⟨decide_eq_false (not_le.2 b), decide_eq_true a⟩)
  refine Submodule.eq_of_le_of_finrank_eq ?_ (rk_move γ _)
  rintro _ ⟨v, hv, rfl⟩
  rw [stdSub_eq] at hv ⊢
  exact k v hv

theorem chain_eq {v : SubspaceFlagVertex K N} {E F : CoordSubspace K N} (hE : E ∈ v.fl) (hF : F ∈ v.fl) (h : finrank K E = finrank K F) : E = F :=
  (v.chain.total hE hF).elim (fun l => Submodule.eq_of_le_of_finrank_eq l h)
    fun l => (Submodule.eq_of_le_of_finrank_eq l h.symm).symm

theorem chain_le {v : SubspaceFlagVertex K N} {E F : CoordSubspace K N} (hE : E ∈ v.fl) (hF : F ∈ v.fl) (h : finrank K E ≤ finrank K F) : E ≤ F :=
  (v.chain.total hE hF).elim id fun l => (Submodule.eq_of_le_of_finrank_le l h).ge

theorem exists_frame (σ : Finset ℕ) (hN : ∀ d ∈ σ, d ≤ N) (F : ℕ → CoordSubspace K N) (hr : ∀ d ∈ σ, finrank K (F d) = d)
    (mono : ∀ c ∈ σ, ∀ d ∈ σ, c ≤ d → F c ≤ F d) : ∃ γ : GeneralLinearOver K N, ∀ d ∈ σ, CoordSubspace.move γ (F d) = stdSub K N d := by
  induction σ using Finset.induction_on_min with
  | empty => exact ⟨1, by simp⟩
  | insert a s lt ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hN hr mono ⊢
    obtain ⟨γ, hγ⟩ := ih hN.2 hr.2 fun c hc d hd => (mono.2 c hc).2 d hd
    obtain ⟨g, hg, hC⟩ := ArtinSoluble.X.Z4.Tits.exists_move (A := CoordSubspace.move γ (F a)) (B := stdSub K N a)
      (C := ⨅ d ∈ s, stdSub K N d)
      (le_iInf₂ fun d hd => ((CoordSubspace.move γ).monotone (mono.1.2 d hd (lt d hd).le)).trans (hγ d hd).le)
      (le_iInf₂ fun d hd => std_mono (lt d hd).le) (by rw [rk_move, hr.1, rk_std hN.1])
    let h : GeneralLinearOver K N := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
    have hh : ∀ v, h.val.mulVecLin v = g v := fun v => by
      have e := Matrix.GeneralLinearGroup.toLin.apply_symm_apply (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
      exact congrArg (fun u : LinearMap.GeneralLinearGroup K (Fin N → K) => (u : (Fin N → K) →ₗ[K] (Fin N → K)) v) e
    refine ⟨h * γ, ?_, fun d hd => ?_⟩
    · rw [move_mul]
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [rk_move, rk_move, hr.1, rk_std hN.1])
      rintro _ ⟨v, hv, rfl⟩
      rw [hh]; exact hg v hv
    · rw [move_mul, hγ d hd]
      refine Submodule.eq_of_le_of_finrank_eq ?_ (rk_move _ _)
      rintro _ ⟨v, hv, rfl⟩
      rw [hh, ← sub_add_cancel (g v) v]
      exact Submodule.add_mem _ ((iInf₂_le (f := fun d (_ : d ∈ s) => stdSub K N d) d hd : _) (hC v)) hv

theorem move_mem_flag_smul {γ : GeneralLinearOver K N} {v : SubspaceFlagVertex K N} {F : CoordSubspace K N} (h : F ∈ v.fl) : CoordSubspace.move γ F ∈ (γ • v).fl := by
  rw [mem_smul', move_eq, OrderIso.apply_symm_apply]; exact h

theorem exists_move_eq_of_mem_smul_fl {γ : GeneralLinearOver K N} {v : SubspaceFlagVertex K N} {F : CoordSubspace K N} (h : F ∈ (γ • v).fl) :
    ∃ E ∈ v.fl, CoordSubspace.move γ E = F :=
  ⟨_, mem_smul'.1 h, by rw [move_eq, OrderIso.symm_apply_apply]⟩

def Moves (σ : Finset ℕ) (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) : Prop := ∀ v ∈ s, ∀ j ∈ σ, stdSub K N j ∈ (γ • v).fl

def Ok (σ : Finset ℕ) (s : List (SubspaceFlagVertex K N)) : Prop := ∀ d ∈ σ, SharesDim s d

theorem parabolicCondition_of_subset {σ : Finset ℕ} {s t : List (SubspaceFlagVertex K N)} (l : t ⊆ s) (h : Ok σ s) : Ok σ t := fun d hd =>
  (h d hd).imp fun _ k => ⟨k.1, fun v hv => k.2 v (l hv)⟩

theorem ok_map_smul {σ : Finset ℕ} {s : List (SubspaceFlagVertex K N)} (γ : GeneralLinearOver K N) (h : Ok σ s) : Ok σ (s.map (γ • ·)) := fun d hd => by
  obtain ⟨F, e, k⟩ := h d hd
  refine ⟨CoordSubspace.move γ F, (rk_move γ F).trans e, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  exact move_mem_flag_smul (k w hw)

variable {σ : Finset ℕ} (hσ : σ ⊆ Finset.Ioo 0 N)
include hσ

theorem le_N {d : ℕ} (h : d ∈ σ) : d ≤ N := (Finset.mem_Ioo.1 (hσ h)).2.le

omit hσ in
theorem moves_unique {t : List (SubspaceFlagVertex K N)} (ne : t ≠ []) {γ γ' : GeneralLinearOver K N} (h : Moves σ γ t) (h' : Moves σ γ' t) :
    γ' * γ⁻¹ ∈ AutomorphicCohomology.standardParabolic K N σ := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil t ne
  refine mem_standardParabolic_of_move_eq fun j hj => ?_
  obtain ⟨E, hE, e⟩ := exists_move_eq_of_mem_smul_fl (h v hv j hj)
  obtain ⟨E', hE', e'⟩ := exists_move_eq_of_mem_smul_fl (h' v hv j hj)
  obtain rfl : E = E' := chain_eq hE hE' (by rw [← rk_move γ E, ← rk_move γ' E', e, e'])
  rw [move_mul, move_inv e, e']

theorem exists_moves {s : List (SubspaceFlagVertex K N)} (h : Ok σ s) : ∃ γ, Moves σ γ s := by
  by_cases ne : s = []
  · exact ⟨1, by simp [Moves, ne]⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil s ne
  choose F hr hF using h
  let G : ℕ → CoordSubspace K N := fun d => if hd : d ∈ σ then F d hd else ⊥
  obtain ⟨γ, hγ⟩ := exists_frame σ (fun d hd => le_N hσ hd) G (fun d hd => (congrArg (fun E : CoordSubspace K N => finrank K E) (dif_pos hd)).trans (hr d hd))
    fun c hc d hd l => by
      rw [show G c = F c hc from dif_pos hc, show G d = F d hd from dif_pos hd]
      exact chain_le (hF c hc v hv) (hF d hd v hv) (by rw [hr, hr]; exact l)
  refine ⟨γ, fun w hw j hj => ?_⟩
  have e := hγ j hj
  rw [show G j = F j hj from dif_pos hj] at e
  rw [← e]; exact move_mem_flag_smul (hF j hj w hw)

theorem ok_list_of_moves {s : List (SubspaceFlagVertex K N)} {γ : GeneralLinearOver K N} (h : Moves σ γ s) : Ok σ s := fun j hj => by
  refine ⟨CoordSubspace.move γ⁻¹ (stdSub K N j), (rk_move _ _).trans (rk_std (le_N hσ hj)), fun v hv => ?_⟩
  obtain ⟨E, hE, e⟩ := exists_move_eq_of_mem_smul_fl (h v hv j hj)
  rwa [move_inv e]

theorem ok_map_standardFlagVertex_val (t : List (StandardFlagVertex K N σ)) : Ok σ (t.map Subtype.val) := fun j hj =>
  ⟨stdSub K N j, rk_std (le_N hσ hj), fun v hv => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hv; exact w.2 j hj⟩

omit hσ

theorem stdAct_val (γ : AutomorphicCohomology.standardParabolic K N σ) (v : StandardFlagVertex K N σ) : (stdAct σ γ v).1 = (γ : GeneralLinearOver K N) • v.1 := by
  have hv : ∀ j ∈ σ, stdSub K N j ∈ ((γ : GeneralLinearOver K N) • v.1).fl := fun j hj => by
    have := move_mem_flag_smul (γ := (γ : GeneralLinearOver K N)) (v.2 j hj)
    rwa [move_of_mem γ.2 hj] at this
  simp only [stdAct, dif_pos hv]

variable (K N σ) in
def v0 : StandardFlagVertex K N σ :=
  ⟨⟨1, stdSub K N '' (σ : Set ℕ), by
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ -
      exact (le_total a b).imp std_mono std_mono⟩, fun j hj => ⟨j, hj, rfl⟩⟩

variable (σ) in
def mv (γ : GeneralLinearOver K N) (v : SubspaceFlagVertex K N) : StandardFlagVertex K N σ :=
  if hv : ∀ j ∈ σ, stdSub K N j ∈ (γ • v).fl then ⟨γ • v, hv⟩ else v0 K N σ

theorem mv_val {γ : GeneralLinearOver K N} {s : List (SubspaceFlagVertex K N)} (h : Moves σ γ s) {v : SubspaceFlagVertex K N} (hv : v ∈ s) :
    (mv σ γ v).1 = γ • v := by simp only [mv, dif_pos (h v hv)]

variable {p : ℕ} {R W : Type} [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  {X : Side p K} {𝒮 : Submodule R (GA K N → W)}

theorem flagSystem_sub_eq {i : ℕ} {s : List (SubspaceFlagVertex K N)} (h : Ok σ s) : (Y X 𝒮 σ i).sub s = 𝒮 := by
  simp only [Y]; exact if_pos h

theorem sub_not {i : ℕ} {s : List (SubspaceFlagVertex K N)} (h : ¬ Ok σ s) : (Y X 𝒮 σ i).sub s = ⊥ := by
  simp only [Y]; exact if_neg h

theorem null_zero (s : List (SubspaceFlagVertex K N)) : (Y X 𝒮 σ 0).null s = ⊥ := by simp [Y]

theorem sub_le {i : ℕ} (s : List (SubspaceFlagVertex K N)) : (Y X 𝒮 σ i).sub s ≤ 𝒮 := by
  by_cases h : Ok σ s
  · rw [flagSystem_sub_eq h]
  · rw [sub_not h]; exact bot_le

theorem sub_cases {i : ℕ} {s : List (SubspaceFlagVertex K N)} {a : GA K N → W} (h : a ∈ (Y X 𝒮 σ i).sub s) : Ok σ s ∨ a = 0 := by
  by_cases k : Ok σ s
  · exact .inl k
  · rw [sub_not k] at h; exact .inr ((Submodule.mem_bot R).1 h)

variable (hv : (X.sys 𝒮 ∅).Valid)
include hv

theorem rho_mem (γ : GeneralLinearOver K N) {a : GA K N → W} (ha : a ∈ 𝒮) : (X.sys 𝒮 ∅).ρ γ a ∈ 𝒮 := hv.sub_act γ [] a ha

theorem rho_zero (γ : GeneralLinearOver K N) : (X.sys 𝒮 ∅).ρ γ 0 = 0 := (hv.lin γ).map_zero

theorem valid_Y (σ : Finset ℕ) : (Y X 𝒮 σ 0).Valid where
  act_one := hv.act_one
  act_mul := hv.act_mul
  free := hv.free
  lin := hv.lin
  ρ_one := hv.ρ_one
  ρ_mul := hv.ρ_mul
  sub_anti t s _ l := by
    by_cases h : Ok σ s
    · rw [flagSystem_sub_eq h, flagSystem_sub_eq (parabolicCondition_of_subset l h)]
    · rw [sub_not h]; exact bot_le
  null_anti t s _ _ := by rw [null_zero, null_zero]
  sub_act γ s a ha := by
    rcases sub_cases ha with h | rfl
    · rw [flagSystem_sub_eq (X := X) (𝒮 := 𝒮) h] at ha
      rw [flagSystem_sub_eq (s := s.map ((Y X 𝒮 σ 0).act γ)) (ok_map_smul γ h)]; exact rho_mem hv γ ha
    · rw [show (Y X 𝒮 σ 0).ρ γ 0 = 0 from rho_zero hv γ]; exact Submodule.zero_mem _
  null_act γ s a ha := by
    rw [null_zero, Submodule.mem_bot] at ha ⊢
    rw [ha]; exact rho_zero hv γ

theorem valid_std (σ : Finset ℕ) : (Φstd X 𝒮 σ).Valid where
  act_one v := Subtype.ext ((stdAct_val 1 v).trans (hv.act_one v.1))
  act_mul γ γ' v := Subtype.ext <| by
    change (stdAct σ (γ * γ') v).1 = (stdAct σ γ (stdAct σ γ' v)).1
    rw [stdAct_val, stdAct_val, stdAct_val]; exact hv.act_mul _ _ v.1
  free γ v h := Subtype.ext (hv.free γ v.1 ((stdAct_val γ v).symm.trans (congrArg Subtype.val h)))
  lin γ := hv.lin γ
  ρ_one := hv.ρ_one
  ρ_mul γ γ' := hv.ρ_mul γ γ'
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ _ := le_rfl
  sub_act γ _ _ ha := rho_mem hv γ ha
  null_act γ _ a ha := by
    rw [(Submodule.mem_bot R).1 ha]; exact (Submodule.mem_bot R).2 (rho_zero hv γ)

omit hv
include hσ

theorem isMap_val : (Φstd X 𝒮 σ).IsMap (Y X 𝒮 σ 0) (fun γ : AutomorphicCohomology.standardParabolic K N σ => (γ : GeneralLinearOver K N)) Subtype.val id where
  act γ v := stdAct_val γ v
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ _ := rfl
  sub s _ a ha := by rw [flagSystem_sub_eq (ok_map_standardFlagVertex_val hσ s)]; exact ha
  null s _ a _ ha := by rw [null_zero]; exact ha

omit hσ

variable (X 𝒮 σ) in
def eta (s : List (SubspaceFlagVertex K N)) (a : GA K N → W) : (Φstd X 𝒮 σ).Ch :=
  if e : ∃ γ, Moves σ γ s then (Φstd X 𝒮 σ).of (s.map (mv σ e.choose)) ((X.sys 𝒮 ∅).ρ e.choose a) else 0

include hv hσ

omit hσ in
theorem eta_eq {γ : GeneralLinearOver K N} {s : List (SubspaceFlagVertex K N)} (h : Moves σ γ s) {a : GA K N → W} (ha : a ∈ 𝒮) :
    eta σ X 𝒮 s a = (Φstd X 𝒮 σ).of (s.map (mv σ γ)) ((X.sys 𝒮 ∅).ρ γ a) := by
  rw [eta, dif_pos ⟨γ, h⟩]
  generalize hg : Exists.choose _ = γ'
  have h' : Moves σ γ' s := hg ▸ Exists.choose_spec (⟨γ, h⟩ : ∃ γ, Moves σ γ s)
  by_cases ne : s = []
  · simp [ne]
  let δ : AutomorphicCohomology.standardParabolic K N σ := ⟨γ' * γ⁻¹, moves_unique ne h h'⟩
  have eρ : (X.sys 𝒮 ∅).ρ γ' a = (Φstd X 𝒮 σ).ρ δ ((X.sys 𝒮 ∅).ρ γ a) := by
    have := hv.ρ_mul (γ' * γ⁻¹) γ a
    rw [inv_mul_cancel_right] at this
    exact this
  have es : s.map (mv σ γ') = (s.map (mv σ γ)).map ((Φstd X 𝒮 σ).act δ) := by
    rw [List.map_map]
    refine List.map_congr_left fun v m => Subtype.ext ?_
    change (mv σ γ' v).1 = (stdAct σ δ (mv σ γ v)).1
    rw [stdAct_val, mv_val h m, mv_val h' m, ← mul_smul]
    rw [show (δ : GeneralLinearOver K N) * γ = γ' from inv_mul_cancel_right γ' γ]
  rw [eρ, es]
  have h1 : (X.sys 𝒮 ∅).ρ γ a ∈ 𝒮 := rho_mem hv γ ha
  have h2 : (Φstd X 𝒮 σ).ρ δ ((X.sys 𝒮 ∅).ρ γ a) ∈ 𝒮 := rho_mem hv (δ : GeneralLinearOver K N) h1
  exact (Φstd X 𝒮 σ).isCo_of.inv δ (s.map (mv σ γ)) ((X.sys 𝒮 ∅).ρ γ a) h1 h2

omit hσ in
theorem eta_zero (s : List (SubspaceFlagVertex K N)) : eta σ X 𝒮 s 0 = 0 := by
  rw [eta]; split
  · rw [rho_zero hv]; exact Sys.of_zero
  · rfl

theorem eta_isCo : (Y X 𝒮 σ 0).IsCo (eta σ X 𝒮) where
  nil a := by rw [eta]; split <;> simp
  lin s := by
    have h := fun a ha b hb γ => ((Φstd X 𝒮 σ).isCo_of.lin (s.map (mv σ γ))).add _
      (rho_mem hv γ (a := a) (sub_le (σ := σ) (X := X) (i := 0) s ha)) _ (rho_mem hv γ (a := b) (sub_le (σ := σ) (X := X) (i := 0) s hb))
    refine ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩
    · unfold eta; split
      · rw [(hv.lin _).map_add]; exact h a ha b hb _
      · simp
    · unfold eta; split
      · rw [(hv.lin _).map_smul]
        exact ((Φstd X 𝒮 σ).isCo_of.lin _).smul r _ (rho_mem hv _ (sub_le s ha))
      · simp
  null s a _ ha := by
    rw [null_zero, Submodule.mem_bot] at ha
    rw [ha, eta_zero hv]
  inv γ₀ s a ha hb := by
    rcases sub_cases ha with h | rfl
    · obtain ⟨γ, hγ⟩ := exists_moves hσ (ok_map_smul γ₀ h)
      have hγ' : Moves σ (γ * γ₀) s := fun v m j hj => by
        rw [mul_smul]; exact hγ _ (List.mem_map.2 ⟨v, m, rfl⟩) j hj
      have ha' := sub_le s ha
      change eta σ X 𝒮 (s.map (γ₀ • ·)) ((X.sys 𝒮 ∅).ρ γ₀ a) = _
      rw [eta_eq hv hγ (rho_mem hv γ₀ ha'), eta_eq hv hγ' ha', ← hv.ρ_mul, List.map_map]
      congr 1
      refine List.map_congr_left fun v m => Subtype.ext ?_
      change (mv σ γ (γ₀ • v)).1 = _
      rw [mv_val hγ (List.mem_map.2 ⟨v, m, rfl⟩), mv_val hγ' m, mul_smul]
    · rw [show (Y X 𝒮 σ 0).ρ γ₀ 0 = 0 from rho_zero hv γ₀, eta_zero hv, eta_zero hv]

theorem val_psi (x : (Y X 𝒮 σ 0).Ch) :
    (Φstd X 𝒮 σ).map (Y X 𝒮 σ 0) Subtype.val id ((Y X 𝒮 σ 0).desc (eta σ X 𝒮) x) = x := by
  induction x using Sys.Ch.ind with
  | of s a ha =>
    rw [(eta_isCo hσ hv).desc_of ha]
    rcases sub_cases ha with h | rfl
    · obtain ⟨γ, hγ⟩ := exists_moves hσ h
      have ha' := sub_le s ha
      rw [eta_eq hv hγ ha', (isMap_val hσ).map_of (rho_mem hv γ ha')]
      have es : (s.map (mv σ γ)).map Subtype.val = s.map ((Y X 𝒮 σ 0).act γ) := by
        rw [List.map_map]; exact List.map_congr_left fun v m => mv_val hγ m
      rw [es]
      exact (Y X 𝒮 σ 0).isCo_of.inv γ s a ha ((valid_Y hv σ).sub_act γ s a ha)
    · rw [eta_zero hv, map_zero, Sys.of_zero]
  | add x y a b => rw [map_add, map_add, a, b]

theorem psi_deg {n : ℤ} {x : (Y X 𝒮 σ 0).Ch} (hx : x ∈ DifferentialGrading.X n) :
    (Y X 𝒮 σ 0).desc (eta σ X 𝒮) x ∈ DifferentialGrading.X n := by
  refine Sys.mem_of_deg _ (fun s a ha l => ?_) hx
  rw [(eta_isCo hσ hv).desc_of ha, eta]; split
  · exact Sys.of_mem (by rw [List.length_map]; exact l)
  · exact zero_mem _

theorem psi_d (x : (Y X 𝒮 σ 0).Ch) :
    (Y X 𝒮 σ 0).desc (eta σ X 𝒮) (d x) = d ((Y X 𝒮 σ 0).desc (eta σ X 𝒮) x) := by
  induction x using Sys.Ch.ind with
  | of s a ha =>
    rcases sub_cases ha with h | rfl
    · obtain ⟨γ, hγ⟩ := exists_moves hσ h
      have ha' := sub_le s ha
      rw [(eta_isCo hσ hv).desc_d (valid_Y hv σ) ha, (eta_isCo hσ hv).desc_of ha, eta_eq hv hγ ha',
        (valid_std hv σ).d_of (rho_mem hv γ ha'), ArtinSoluble.Z.K.cob_map]
      exact ArtinSoluble.Z.K.cob_congr fun t u _ => eta_eq hv (fun v m => hγ v (u m)) ha'
    · simp
  | add x y a b => simp only [map_add, a, b]

omit hv in
theorem act_val {ι : Type} (h : ι → (GA K N → W) → (GA K N → W)) (hS : HStable (X.sys 𝒮 ∅) h) (T : FreeAlgebra R ι)
    (x : (Φstd X 𝒮 σ).Ch) :
    (Φstd X 𝒮 σ).map (Y X 𝒮 σ 0) Subtype.val id (act (Φstd X 𝒮 σ) h T x) =
      act (Y X 𝒮 σ 0) h T ((Φstd X 𝒮 σ).map (Y X 𝒮 σ 0) Subtype.val id x) := by
  induction T using FreeAlgebra.induction generalizing x with
  | grade0 r => simp
  | grade1 j =>
    have ne : [(default : SubspaceFlagVertex K N)] ≠ [] := by simp
    have hm : ∀ a ∈ 𝒮, h j a ∈ 𝒮 := fun a ha => (hS j).sub _ ne a ha
    have hl : LinOn 𝒮 (h j) := (hS j).lin _ ne
    have m : (Φstd X 𝒮 σ).IsMap (Φstd X 𝒮 σ) id id (h j) :=
      { act := fun _ _ => rfl
        lin := fun _ _ => hl
        eqv := fun γ _ _ a ha => (hS j).eqv γ _ ne a ha
        sub := fun _ _ a ha => hm a ha
        null := fun _ _ a _ ha => by
          rw [(Submodule.mem_bot R).1 ha, hl.zero]; exact Submodule.zero_mem _ }
    have m' : (Y X 𝒮 σ 0).IsMap (Y X 𝒮 σ 0) id id (h j) :=
      { act := fun _ _ => rfl
        lin := fun s _ => ⟨fun a ha b hb => hl.add a (sub_le s ha) b (sub_le s hb), fun r a ha => hl.smul r a (sub_le s ha)⟩
        eqv := fun γ s _ a ha => (hS j).eqv γ _ ne a (sub_le s ha)
        sub := fun s _ a ha => by
          rw [List.map_id]
          rcases sub_cases ha with k | rfl
          · rw [flagSystem_sub_eq k]; exact hm a (sub_le s ha)
          · rw [hl.zero]; exact Submodule.zero_mem _
        null := fun s _ a _ ha => by
          rw [null_zero, Submodule.mem_bot] at ha ⊢
          rw [ha, hl.zero] }
    simp only [act, FreeAlgebra.lift_ι_apply]
    induction x using Sys.Ch.ind with
    | of t a ha =>
      have ha' : a ∈ 𝒮 := ha
      rw [m.map_of ha, (isMap_val hσ).map_of ha', List.map_id, (isMap_val hσ).map_of (hm a ha'),
        id_eq, id_eq, m'.map_of (show a ∈ (Y X 𝒮 σ 0).sub (t.map Subtype.val) by rw [flagSystem_sub_eq (ok_map_standardFlagVertex_val hσ t)]; exact ha'), List.map_id]
    | add x y a b => simp only [map_add, a, b]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison.YZeroResP4

namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.Ch ArtinAllFields.Cx CohomologyComparison CohomologyComparison.YZeroResP4 in
theorem yZeroRes_holds : CohomologyComparison.YZeroRes := by
  intro p N K R W _ _ _ _ _ X 𝒮 ι h hv hS σ hσ n T kill x hx dx
  obtain ⟨y, hy⟩ := kill _ (psi_deg hσ hv hx) (by rw [← psi_d hσ hv, dx, map_zero])
  refine ⟨(Φstd X 𝒮 σ).map (Y X 𝒮 σ 0) Subtype.val id y, ?_⟩
  rw [((isMap_val hσ).isHom (valid_std hv σ) (valid_Y hv σ)).comm, ← hy, act_val hσ h hS, val_psi hσ hv]

end ArtinAllFieldsProofs.EfAuto
