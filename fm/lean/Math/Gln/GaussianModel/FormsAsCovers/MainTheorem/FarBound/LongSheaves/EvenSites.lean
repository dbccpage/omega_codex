import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Transport Transport.Frame Tests.Filtration
open Grand.Limit (Divisors)
open FormsAsCovers.Language.Thick (coh)
open Summit.Model.Over (IsMultiple toEven_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {γ : 𝔖} {a h k v : Deg H} {M : Y.Mod H} {E : Y.Cx H} {D : Set (P → ℝ)}

variable (γ) in
abbrev turn : Y.Mod H ⥤ Y.Mod H := GrMod.mapCoefficientsFunctor _ (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 Y.C γ).op)

variable (γ M a) in
def evenSiteRowEquiv : ((turn γ).obj M).obj a ≃+ M.obj a := .refl _

theorem Rk_turn {U V : Submodule Y.Cᵐᵒᵖ (((turn γ).obj M).obj a)} {U' V'} (u : ∀ x, evenSiteRowEquiv γ a M x ∈ U' ↔ x ∈ U := by exact fun _ => .rfl)
    (v : ∀ x, evenSiteRowEquiv γ a M x ∈ V' ↔ x ∈ V := by exact fun _ => .rfl) : Rk U V = Rk (A := Y.C) U' V' :=
  (Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 Y.C γ) (evenSiteRowEquiv γ a M) (fun _ _ => rfl) u v).symm

theorem elen_turn_obj : elen (((turn γ).obj M).obj a) = elen (M.obj a) := Rk_turn (U := ⊤) (V := ⊥) (U' := ⊤) (V' := ⊥)

theorem isDefect_turn {T δ} (d : IsDefect T δ) : IsDefect T fun M : Y.Mod H => δ ((turn γ).obj M) where
  le _ _ := (d.le ..).trans_eq elen_turn_obj
  pull f _ _ l := d.pull ((turn γ).map f) fun g m => le_of_eq_of_le (by rw [Rate.elen_kernel_eq_Rk, Rate.elen_kernel_eq_Rk]; exact Rk_turn) (l g m)
  push f a := (d.push ((turn γ).map f) a).trans_eq (congrArg _ (by rw [Rate.elen_cokernel_eq_Rk, Rate.elen_cokernel_eq_Rk]; exact Rk_turn))
  sum M N a := have := preservesBinaryBiproducts_of_preservesBiproducts (turn (Y := Y) (H := H) γ); (d.sub ((turn γ).mapBiprod M N).hom a).trans (d.sum ..)
  twist M := d.twist ((turn γ).obj M)

theorem isMultiple_turn {w N} (m : IsMultiple w ((turn γ).obj M) N) : IsMultiple w M N := fun _ _ _ _ a b x => (m a b x).trans <| congrArg (w * ENNReal.toReal ·) <| Eq.symm <|
  Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 Y.C γ) (.piCongrRight fun j => evenSiteRowEquiv γ (b j) M) (fun _ _ => rfl) (fun _ => exists_congr fun _ => by
    simp only [funext_iff, Model.block_apply]; rfl) fun _ => .rfl

variable (Y H γ D) in
def translatedDefects : Set (Y.Mod H → Deg H → ENNReal) := insert (fun M => offField ((turn γ).obj M)) ((fun g => offSupport g (Y.all.of g 1)) '' {g | g.1 ∈ D})

theorem isDefect_turned (s : AreSmall Y D k) (nef : k ∈ (Y.all.rich H).nef) : ∀ δ ∈ translatedDefects Y H γ D, IsDefect {g : Deg H | Dom (Y.all.rich H) k g} δ :=
  Set.forall_mem_insert.2 ⟨isDefect_turn (s.isDefect nef _ (.inl rfl)), fun _ m => s.isDefect nef _ (.inr m)⟩

theorem offField_spread : offField (Model.Over.spread M) a ≤ offField M a := sInf_le_sInf fun x ⟨α, _, Γ, even, l⟩ => by
  let e := Model.Over.unspread M a
  refine ⟨α, inferInstance, ⟨Γ.1.comap (e.toAddMonoidHom.prodMap (DistribSMul.toAddMonoidHom _ regroup⁻¹)), MulOpposite.op_surjective.forall.2 fun c p m => ?_⟩, fun c p m => ?_,
    le_of_eq_of_le (.symm (congrArg₂ _ (Model.Over.Rk_spread (fun _ => .rfl) fun x => ⟨?_, ?_⟩) (Model.Over.Rk_spread (fun x => ?_) fun _ => .rfl))) l⟩
  · refine Set.mem_of_eq_of_mem (s := Γ.carrier) ?_ (Γ.smul_mem (.op (regroup⁻¹ • c)) m)
    exact Prod.ext rfl (funext fun j => smul_mul' regroup⁻¹ (p.2 j) c)
  · refine Set.mem_of_eq_of_mem (s := Γ.carrier) (Prod.ext ?_ (funext fun j => ?_)) (even (ev <| c ·) _ m)
    · have := Model.Over.unspread_mul M (Model.Over.const_mem_sub c a) p.1
      rwa [show Y.toEven (Y.const c) = Y.const (ev <| c ·) from funext fun n => (map_ev ..).symm, Model.Over.mul, Model.Over.mul, sub_self] at this
    change regroup⁻¹ • (_ * p.2 j) = _ * regroup⁻¹ • p.2 j
    rw [← ev_mk, smul_mul', inv_smul_eq_iff.2 (regroup_smul _).1.symm]
  · rintro ⟨⟨v, w⟩, m, rfl⟩; exact ⟨(v, regroup • w), show (_, regroup⁻¹ • regroup • w) ∈ Γ by rwa [inv_smul_smul], rfl⟩
  · rintro ⟨_, m, rfl⟩; exact ⟨_, m, rfl⟩
  · change _ ↔ (_, regroup⁻¹ • (0 : α → Y.C)) ∈ Γ; rw [smul_zero]; rfl

variable (Y H) in
def evenMoves : Rate.Moves (Y.all.deg H) .univ :=
  have key (J : Site ↪ Site) {g : Deg H} {s} (m : s ∈ Y.all.sec g) : (move J <| s ·) ∈ Y.all.sec g ∧
      ∃ θ ∈ Y.all.deg H 0, ∃ θ' ∈ Y.all.deg H 0, θ * θ' = 1 ∧ θ' * θ = 1 ∧ θ * Y.all.of g s * θ' = Y.all.of g (move J <| s ·) := by
    obtain ⟨γ, e⟩ := exists_move_on J (Set.countable_range s)
    obtain ⟨θ, a, θ', b, i, k⟩ := Y.hasSwaps γ s
    have n : θ * s ∈ Y.all.sec g := by simpa using Y.all.mul a m
    rw [show (move J <| s ·) = γ • s from funext fun n => e _ ⟨n, rfl⟩, ← k]
    exact ⟨by simpa using Y.all.mul n b, _, of_mem 0 θ, _, of_mem 0 θ', by rw [← of_mul (g := 0) (g' := 0) a b (add_zero _), i, of_one],
      by rw [← of_mul (g := 0) (g' := 0) b a (add_zero _), show θ' * θ = 1 from funext fun n => mul_eq_one_symm (congrFun i n), of_one],
      by rw [← of_mul (g := 0) a m (zero_add _), ← of_mul (g' := 0) n b (add_zero _)]⟩
  letI f := Y.evenMap H
  ⟨f.alg, f.alg_mem _ _, fun z => by
    classical
    rw [← DirectSum.sum_support_decompose (Y.all.deg H) z.1, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨s, m, e⟩ := exists_of (DirectSum.decompose (Y.all.deg H) z.1 g).2
    obtain ⟨θ, a, θ', -, i, -, k⟩ := (key TestsBoundedBy.even m).2
    rw [e, (commute_decompose a (Subring.mem_center_iff.1 z.2 θ) g).eq, mul_assoc, i, mul_one] at k
    exact (e ▸ f.alg_of m).trans k.symm, fun _ e => by
    obtain ⟨s, m, rfl⟩ := exists_of e
    obtain ⟨n, θ, a, θ', b, i, j, k⟩ := key TestsBoundedBy.odd m
    refine ⟨θ, a, θ', b, i, j, fun x => k ▸ ?_⟩
    induction x using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
    | zero => simp
    | add _ _ a b => exact map_add f.alg .. ▸ a.add_right b
    | homogeneous x =>
      obtain ⟨t, m, e⟩ := exists_of x.2
      rw [← e, f.alg_of m]
      exact (of_mul n (toEven_mem m) rfl).symm.trans (.trans (congrArg _ (funext fun n => (commute_evenEmbedding_oddEmbedding (t n) (s n)).eq.symm)) (of_mul (toEven_mem m) n (add_comm ..)))⟩

abbrev moved (E : Y.Cx H) : Y.Cx H := ((evenMoves Y H).on 0).obj E

section
open Rate.Fast
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R]
  [BigLength R] (M : Rate.Moves 𝒜 .univ)

omit [BigLength R] in
theorem map_restrict (N : GrMod 𝒜 (ModuleCat.{0} R)) (f g : R →+* R) (p : G →+ G) (q : B →+* B) (m : ∀ a x, x ∈ 𝒜 a → q x ∈ 𝒜 (p a)) :
    (N.restrict p q m).map (ModuleCat.restrictScalars (f.comp g)) = ((N.map (ModuleCat.restrictScalars f)).restrict p q m).map (ModuleCat.restrictScalars g) := rfl

theorem models_on (E : 𝔸.Mod R) : ∃ K L, Models _ K E ∧ Models _ L ((M.on 0).obj E) ∧ ∀ j, Nonempty (L.homology j ≅ (M.res 𝔸 R 0).obj (K.homology j)) :=
  let ⟨K, m⟩ := exists_models E; let F := M.res 𝔸 R 0
  ⟨K, (F.mapHomologicalComplex _).obj K, m, ⟨⟨(model _ _ F).on m.iso.some⟩,
    fun _ => ((M.hom _).saturated_res_iff (K := (twistComplex _ _ 0).obj K)).2 (saturated_twist.2 (m.saturated _))⟩, fun j => ⟨(K.sc j).mapHomologyIso F⟩⟩

theorem rank_on {a b s} (m : s ∈ 𝒜 (b - a)) (j) (E : 𝔸.Mod R) : rank ((coh j ((M.on 0).obj E)).act a b s) = rank ((coh j E).act a b (M.map s)) := by
  obtain ⟨K, L, p, q, e⟩ := models_on M E
  let i c := (GrMod.eval _ _ c).mapIso (e j).some
  conv_rhs => rw [← add_zero a, ← add_zero b]
  rw [Language.Thick.rank_model q.iso.some (q.2 _) (q.2 _), Language.Thick.rank_model p.iso.some (p.2 _) (p.2 _), ← imageLength_comp_mono _ (i b).hom,
    show _ ≫ (i b).hom = (i a).hom ≫ _ from (e j).some.hom.comm .., imageLength_epi_comp, M.res_act _ _ m]

theorem stray_on {T δ δ'} (d : IsDefect T δ) (d' : IsDefect T δ') {a} (le : ∀ N, δ' (((M.hom 𝔸).res R).obj N) a ≤ δ N a) (E : 𝔸.Mod R) :
    stray δ' (coh 0 ((M.on 0).obj E)) a ≤ stray δ (coh 0 E) a := by
  obtain ⟨K, L, p, q, e⟩ := models_on M E
  rw [← ENNReal.ofReal_le_ofReal_iff (stray_nonneg ..), ← d'.models q, ← d.models p]
  exact (d'.sub (e 0).some.hom a).trans ((le _).trans_eq ((d.twist ..).trans (by rw [add_zero])))

end

theorem size_moved : size h (moved E) = size h E := by
  rw [size_eq_sum, size_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => (hasSum_row ..).unique ((hasSum_row ..).congr_fun fun j => by simp only [Language.Thick.len_coh, Rate.Moves.homologyLength_on_obj, add_zero])

set_option maxHeartbeats 800000 in
theorem rank_moved {s} (m : s ∈ Y.all.sec v) (j a) : rank ((coh j (moved E)).act a (a + v) (Y.all.of v s)) = rank ((coh j E).act a (a + v) (Y.all.of v (Y.toEven s))) :=
  (rank_on (evenMoves Y H) (by simpa using of_mem (F := Y.all) v s) j E).trans (congrArg (fun x => rank ((coh j E).act a (a + v) x)) ((Y.evenMap H).alg_of m))

theorem loss_moved {s} (m : s ∈ Y.all.sec v) : loss h v (Y.all.of v s) (moved E) = loss h v (Y.all.of v (Y.toEven s)) E := by
  rw [loss_eq_sum, loss_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => (hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => by
    simp only [isoError_eq, rank_moved m, Language.Thick.len_coh, Rate.Moves.homologyLength_on_obj, add_zero])

theorem thin_moved : thin (injective Y H) h v (moved E) ≤ thin (injective Y H) h v E := thin_le_units (thin_nonneg ..) fun s m u => by
  rw [← loss_eq_sum, loss_moved m]; exact loss_le_thin ⟨_, _, toEven_mem m, u.map _, rfl⟩ (of_mem ..)

theorem turn_res (M : Y.Mod H) : (turn (γ * regroup⁻¹)).obj ((Y.evenMap H).res M) = Model.Over.spread ((turn γ).obj M) := by
  have key f (e : f = (MulSemiringAction.toRingHom 𝔖 Y.C γ).op.comp (MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op) :
      ((Y.evenMap H).res M).map (ModuleCat.restrictScalars f) = Model.Over.spread ((turn γ).obj M) := by subst e; exact map_restrict ..
  exact key _ (RingHom.ext fun c => congrArg MulOpposite.op (mul_smul γ regroup⁻¹ c.unop))

theorem neat_translatedDefects_moved (s : AreSmall Y D v) (nef : v ∈ (Y.all.rich H).nef) (n : IsNearlyRegularComplex (Y.all.rich H) (translatedDefects Y H γ D) k 0 E) :
    IsNearlyRegularComplex (Y.all.rich H) (translatedDefects Y H (γ * regroup⁻¹) D) k 0 (moved E) := fun a m => by
  refine ⟨tail_iff.1 (by simpa only [Tail, Language.Thick.len_coh, Rate.Moves.homologyLength_on_obj, add_zero] using tail_iff.2 (n m).1), ?_⟩
  rintro _ (rfl | ⟨g, i, rfl⟩)
  swap; · rw [stray_support, rank_moved (Y.all.one (s _ i).1), map_one, ← stray_support]; exact (n m).2 _ (.inr ⟨g, i, rfl⟩)
  have d γ := isDefect_turned (γ := γ) s nef _ (.inl rfl)
  exact (stray_on (evenMoves Y H) (d γ) (d (γ * regroup⁻¹)) (fun N => (congrArg (offField · a) (turn_res (γ := γ) N)).trans_le offField_spread) E).trans ((n m).2 _ (.inl rfl))

theorem neat_translatedDefects_one₂ (n : IsNearlyRegularComplex (Y.all.rich H) (defects Y H D) k 0 E) : IsNearlyRegularComplex (Y.all.rich H) (translatedDefects Y H 1 D) k 0 E := by
  have key f (e : f = RingHom.id Y.Cᵐᵒᵖ) : (fun M : Y.Mod H => offField (M.map (ModuleCat.restrictScalars f))) = offField := by subst e; rfl
  rwa [defects, ← key (MulSemiringAction.toRingHom 𝔖 Y.C 1).op (by ext; simp)] at n

end FormsAsCovers.Summit.Far.Long
