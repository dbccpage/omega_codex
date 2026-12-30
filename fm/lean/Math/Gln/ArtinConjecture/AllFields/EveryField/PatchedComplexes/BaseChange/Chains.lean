import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedBaseChange
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx
open An.KosBC (Comm)
variable {p N : ℕ} [Fact p.Prime] {K R R' H W W' M M' ι : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {φ : R →+* R'}
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']

section
variable {w : W →ₛₗ[φ] W'} {f : M →ₛₗ[φ] M'}

theorem univ_of_isBaseChange (h : IsBC w) : Univ w := by
  obtain ⟨ι, b, b', e⟩ := h
  refine ⟨fun g => ⟨b'.constr ℕ (g ∘ b), LinearMap.congr_fun (f := (b'.constr ℕ (g ∘ b)).comp w) (b.ext fun k => by simp [e])⟩, fun g g' h => ?_⟩
  exact LinearMap.congr_fun (b'.ext fun k => e k ▸ h _)

theorem exists_isBC_of_linearEquiv (h : IsBC w) (E : W ≃ₗ[R] M) (E' : W' ≃ₗ[R'] M') : ∃ f : M →ₛₗ[φ] M', IsBC f ∧ ∀ v, f (E v) = E' (w v) :=
  let ⟨ι, b, b', e⟩ := h
  ⟨E'.toLinearMap.comp (w.comp E.symm.toLinearMap), ⟨ι, b.map E, b'.map E', by simp [e]⟩, by simp⟩

theorem isBC_finsupp_mapRange (h : IsBC w) : IsBC (Finsupp.mapRange.linearMap (α := ι) w) :=
  let ⟨_, b, b', e⟩ := h
  ⟨_, Finsupp.basis fun _ => b, Finsupp.basis fun _ => b', by simp [e]⟩

theorem exists_proj [DifferentialGrading M] (h : IsDifferentialGraded R M) (n) : ∃ P : M →ₗ[R] h.cx.X n, (∀ x, P (h.val n x) = x) ∧ ∀ i ≠ n, ∀ x, P (h.val i x) = 0 := by
  obtain ⟨G, -, e⟩ := ExactFreeChains.exists_glue h h 0 (σ := fun i => i) (fun i => if i = n then 𝟙 _ else 0) (by simp)
  have (x : M) : G x ∈ h.term n := by
    refine ExactFreeChains.val_ind (P := (G · ∈ h.term n)) h (fun i x => ?_) (fun _ _ a b => by simpa using add_mem a b) x
    rw [e]; split_ifs with k
    · subst k; exact h.val_mem x
    · simp
  exact ⟨G.codRestrict _ this, fun x => h.val_injective ((e n x).trans (by simp)), fun i k x => h.val_injective ((e i x).trans (by simp [k]))⟩

structure Val [DifferentialGrading M] [DifferentialGrading M'] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R' M') (f : M →ₛₗ[φ] M') (m : SemilinearChainMap₂ φ h.cx k.cx) : Prop where
  eq : ∀ n x, k.val n (m.f n x) = f (h.val n x)

structure SemilinearChainMap₂.IsUniversalChainMap {Y Y'} (m : SemilinearChainMap₂ φ Y Y') : Prop where
  univ : ∀ n, Univ (m.f n)

theorem Val.sq [DifferentialGrading M] [DifferentialGrading M'] [DifferentialGrading W] [DifferentialGrading W'] {h k h' k' m m'} (a : Val h k f m) (b : Val h' k' w m') {g : M →ₗ[R] W} {g' : M' →ₗ[R'] W'} (hg : IsHom 0 g)
    (hg' : IsHom 0 g') (e : ∀ x, g' (f x) = w (g x)) : m.IsCommutingSemilinearSquare m' (h.toHom h' g) (k.toHom k' g') := fun n v =>
  k'.val_injective (by rw [k.val_toHom k' hg', a.eq, b.eq, h.val_toHom h' hg, e])

theorem exists_sc [DifferentialGrading M] [DifferentialGrading M'] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R' M') (hf : IsHom 0 f) (U : Univ f) :
    ∃ m : SemilinearChainMap₂ φ h.cx k.cx, m.IsUniversalChainMap ∧ Val h k f m := by
  obtain ⟨m, e⟩ : ∃ m : ∀ n, h.cx.X n →ₛₗ[φ] k.cx.X n, ∀ n x, k.val n (m n x) = f (h.val n x) :=
    ⟨fun n => (f.comp (h.val n)).codRestrict (k.term n) fun x => show _ ∈ DifferentialGrading.X (-n) from add_zero (-n) ▸ hf.deg (h.val_mem x), fun _ _ => rfl⟩
  refine ⟨⟨m, fun i j v => ?_⟩, ⟨fun n => ⟨fun g => ?_, fun g g' c v => ?_⟩⟩, ⟨e⟩⟩
  · by_cases r : i + 1 = j
    · exact k.val_injective (by rw [k.val_d r, e, e, h.val_d r, hf.comm])
    · simp [h.cx.shape i j r, k.cx.shape i j r]
  · obtain ⟨P, a, -⟩ := exists_proj h n
    obtain ⟨G, b⟩ := U.lift (g.comp P)
    exact ⟨G ∘ₗ k.val n, by simp [e, a, b]⟩
  obtain ⟨P, a, b⟩ := exists_proj k n
  rw [← a v]
  refine U.ext (g ∘ₗ P) (g' ∘ₗ P) (ExactFreeChains.val_ind h (fun i x => ?_) (by simp +contextual)) _
  obtain rfl | ne := eq_or_ne i n
  · simpa [← e, a] using c x
  · simp [← e, b i ne]

structure IsFunctionBaseChange (w : W →ₛₗ[φ] W') (P : Submodule R (ι → W)) (P' : Submodule R' (ι → W')) : Prop where
  ex : ∃ c : P →ₛₗ[φ] P', Univ c ∧ ∀ f, (c f).1 = w ∘ f.1

theorem isFunctionBaseChange_sum {L : Type} (q : ι → L) (P Q : Submodule R (ι → W)) (P' Q' : Submodule R' (ι → W')) (h : ∃ c : P →ₛₗ[φ] P', IsBC c ∧ ∀ f a, (c f).1 a = w (f.1 a))
    (e : ∃ E : (L →₀ P) ≃ₗ[R] Q, ∀ z a, (E z).1 a = (z (q a)).1 a) (e' : ∃ E : (L →₀ P') ≃ₗ[R'] Q', ∀ z a, (E z).1 a = (z (q a)).1 a) : IsFunctionBaseChange w Q Q' := by
  obtain ⟨c, b, h⟩ := h
  obtain ⟨E, e⟩ := e
  obtain ⟨E', e'⟩ := e'
  obtain ⟨C, b, k⟩ := exists_isBC_of_linearEquiv (isBC_finsupp_mapRange b) E E'
  exact ⟨C, univ_of_isBaseChange b, E.surjective.forall.2 fun v => funext fun a => by rw [k, Function.comp_apply, e, e']; exact h _ a⟩

theorem IsFunctionBaseChange.mem {P P'} (h : IsFunctionBaseChange (ι := ι) w P P') {f} (m : f ∈ P) : w ∘ f ∈ P' := let ⟨c, _, k⟩ := h.ex; k ⟨f, m⟩ ▸ (c ⟨f, m⟩).2

theorem univ_change {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R' W'} (v : Ψ.Valid) (v' : Ψ'.Valid) (h : IsChange w Ψ Ψ') (nl : ∀ s, Ψ.null s = ⊤ ∨ Ψ'.null s = ⊥)
    (ex : ∀ s, IsFunctionBaseChange w (Ψ.sub s) (Ψ'.sub s)) : Univ (change w Ψ Ψ') := by
  choose c U e using fun s => (ex s).ex
  refine ⟨fun g => ?_, fun g g' k => LinearMap.congr_fun (Sys.hom_ext fun s _ f m =>
    (U s).ext (g ∘ₗ (Ψ'.isCo_of.lin s).lm) (g' ∘ₗ (Ψ'.isCo_of.lin s).lm) (fun f => ?_) ⟨f, m⟩)⟩
  swap
  · have := k (Ψ.of s f.1)
    rwa [h.of f.2, ← e] at this
  choose G hG using fun s => (U s).lift (g.comp (Ψ.isCo_of.lin s).lm)
  have ev {s f} (m : f ∈ Ψ.sub s) {x} (k : Subtype.val x = w ∘ f) : G s x = g (Ψ.of s f) := by
    rw [show x = c s ⟨f, m⟩ from Subtype.ext (by rw [k, e]), hG]; rfl
  have zero {s} (z : ∀ f, Ψ.of s f = 0) : ∀ x, G s x = 0 := (U s).ext (G s) 0 fun f => by simp [ev f.2 (e s f), z]
  have co : Ψ'.IsCo fun s f => if m : f ∈ Ψ'.sub s then G s ⟨f, m⟩ else 0 := by
    refine ⟨by simp [zero fun _ => Sys.of_nil], fun s => ⟨fun a m b m' => ?_, fun r a m => ?_⟩, fun s a m n => ?_, fun γ s a m m' => ?_⟩
    · rw [dif_pos m, dif_pos m', dif_pos (add_mem m m'), ← map_add]; rfl
    · rw [dif_pos m, dif_pos (Submodule.smul_mem _ r m), ← map_smul]; rfl
    · rw [dif_pos m]
      obtain k | k := nl s
      · exact zero (fun f => Sys.of_null (by simp [k])) _
      · obtain rfl : a = 0 := by simpa [k] using n
        exact (G s).map_zero
    rw [dif_pos m, dif_pos m']
    refine (U s).ext (G _ ∘ₗ ((v'.lin γ).mk' _).restrict (v'.sub_act γ s)) (G s) (fun f => ?_) ⟨a, m⟩
    rw [ev f.2 (e s f), ← v.of_act γ f.2, h.act]
    exact ev (h.act ▸ v.sub_act γ s _ f.2) ((congrArg (Ψ'.ρ γ) (e s f)).trans (h.eqv γ _).symm)
  refine ⟨Ψ'.desc fun s f => if m : f ∈ Ψ'.sub s then G s ⟨f, m⟩ else 0, fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | of s f m => rw [h.of m, co.desc_of (h.sub s f m), dif_pos (h.sub s f m), ev m rfl]
  | add x y a b => simp only [map_add, a, b]
end

theorem IsOver.congr {κ : Type 1} {top Y Y' Z Z' t t' s s'} (h : IsOver (κ := κ) φ top Y Y' t t') (e : Y ≅ Z) (e' : Y' ≅ Z') (c : Carries e.hom t s)
    (c' : Carries e'.hom t' s') : IsOver φ top Z Z' s s' := by
  have ex {R : Type} [CommRing R] {Y Z : ArtinAllFields.OperatorCalculus.Cx R} (e : Y ≅ Z) {t s} (c : Carries (ι := κ) e.hom t s) : ∃ E : ∀ n, Y.X n ≃ₗ[R] Z.X n,
      (∀ i j v, (Z.d i j).hom (E i v) = E j ((Y.d i j).hom v)) ∧ ∀ T n v, ((s T).f n).hom (E n v) = E n (((t T).f n).hom v) :=
    ⟨fun n => (HomologicalComplex.Hom.isoApp e n).toLinearEquiv, fun i j v => congr($(e.hom.comm i j).hom v), fun T n v => congr(($((c T).symm).f n).hom v)⟩
  obtain ⟨E, d, c⟩ := ex e c
  obtain ⟨E', d', c'⟩ := ex e' c'
  obtain ⟨⟨pr, z⟩, m, U, sq⟩ := h
  refine ⟨⟨fun j => .of_equiv (E j), fun j l => (E j).toEquiv.subsingleton_congr.1 (z j l)⟩,
    ⟨fun n => (E' n).toLinearMap.comp ((m.f n).comp (E n).symm.toLinearMap), fun i j => (E i).surjective.forall.2 (by simp [d, d', m.d])⟩,
    fun n => ⟨fun g => ?_, fun g g' k => ?_⟩, fun T n => (E n).surjective.forall.2 (by simp [c, c', sq T n])⟩
  · obtain ⟨G, k⟩ := (U n).lift (g.comp (E n).toLinearMap)
    exact ⟨G ∘ₗ (E' n).symm.toLinearMap, by simp [k]⟩
  · exact (E' n).surjective.forall.2 ((U n).ext (g ∘ₗ (E' n).toLinearMap) (g' ∘ₗ (E' n).toLinearMap) fun v => by simpa using k (E n v))

theorem exists_tot {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} {Ψ : 𝒟 ⥤ ArtinAllFields.OperatorCalculus.Cx R'} [Φ.Additive] [Ψ.Additive]
    (V : CochainComplex 𝒞 ℤ) (V' : CochainComplex 𝒟 ℤ) (m : ∀ a, SemilinearChainMap₂ φ (Φ.obj (V.X a)) (Ψ.obj (V'.X a))) (U : ∀ a n, Univ ((m a).f n))
    (d : ∀ a b, (m a).IsCommutingSemilinearSquare (m b) (Φ.map (V.d a b)) (Ψ.map (V'.d a b))) : ∃ M : SemilinearChainMap₂ φ ((tot Φ).obj V) ((tot Ψ).obj V'), (∀ n, Univ (M.f n)) ∧
      (∀ (T : Φ ⟶ Φ) (T' : Ψ ⟶ Ψ), (∀ a, (m a).IsCommutingSemilinearSquare (m a) (T.app _) (T'.app _)) → M.IsCommutingSemilinearSquare M ((totMap T).app V) ((totMap T').app V')) ∧
      ∀ (f : V ⟶ V) (f' : V' ⟶ V'), (∀ a, (m a).IsCommutingSemilinearSquare (m a) (Φ.map (f.f a)) (Ψ.map (f'.f a))) → M.IsCommutingSemilinearSquare M ((tot Φ).map f) ((tot Ψ).map f') := by
  have (n : ℤ) : ∃ M : ((tot Φ).obj V).X n →ₛₗ[φ] ((tot Ψ).obj V').X n, ∀ a b, a + b = n → ∀ y,
      M ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y) := by
    let _ := Module.compHom (((tot Ψ).obj V').X n) φ
    let g (a b) := (totOf Ψ V' a b n).hom.comp ((m a).f b)
    let F (a b) : (Φ.obj (V.X a)).X b ⟶ .of R (((tot Ψ).obj V').X n) := ModuleCat.ofHom ⟨(g a b).1, (g a b).2⟩
    exact ⟨⟨(totDesc Φ n F).hom.1, (totDesc Φ n F).hom.2⟩, fun a b h y => congr($(totOf_desc h F).hom y)⟩
  choose M e using this
  have ap {R : Type} [CommRing R] {A B C : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ C} {k} (h : f ≫ g = k) (y) : g.hom (f.hom y) = k.hom y := h ▸ rfl
  refine ⟨⟨M, fun i j v => ?_⟩, fun n => ⟨fun g => ?_, fun g g' k v => ?_⟩, fun T T' k n v => ?_, fun f f' k n v => ?_⟩
  swap
  · choose G k using fun a b => (U a b).lift (g.comp (totOf Φ V a b n).hom)
    refine ⟨(totDesc Ψ n fun a b => ModuleCat.ofHom (G a b)).hom, fun v => tot_induction v (fun a b h y => ?_) fun _ _ a b => by simp only [map_add, a, b]⟩
    rw [e n a b h, ap (totOf_desc h _)]; exact k a b y
  all_goals refine tot_induction v (fun a b h y => ?_) fun _ _ a b => by simp only [map_add, a, b]
  · by_cases r : i + 1 = j
    · rw [e i a b h, ap (totOf_d h rfl rfl r), ap (totOf_d h rfl rfl r)]
      simp [Units.smul_def, e j (a + 1) b (by omega), e j a (b + 1) (by omega), d a _ b, SemilinearChainMap₂.d]
    · simp [((tot Φ).obj V).shape i j r, ((tot Ψ).obj V').shape i j r]
  · exact (U a b).ext (g ∘ₗ (totOf Ψ V' a b n).hom) (g' ∘ₗ (totOf Ψ V' a b n).hom) (fun y => by simp only [LinearMap.comp_apply, ← e n a b h]; exact k _) y
  · simp [e n a b h, ap (totOf_totMap _), k a b]
  · simp [e n a b h, ap (totOf_map _), k a b]

theorem projective_tot {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive] {V : CochainComplex 𝒞 ℤ}
    (h : ∀ a b, Module.Free R ((Φ.obj (V.X a)).X b)) (n) : Module.Projective R (((tot Φ).obj V).X n) :=
  have : Projective (((tot Φ).obj V).X n) :=
    ⟨fun f e _ => ⟨totDesc Φ n fun a b => Projective.factorThru (totOf Φ V a b n ≫ f) e, tot_ext fun a b h => by simp [totOf_desc_assoc h]⟩⟩
  inferInstance

variable (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)} {𝔅 : Set (GA K N × H × R)} {𝔅' : Set (GA K N × H × R')}

variable (𝔅 𝔅') in
def IsInducedBaseChange (V : Rep.{0} R H) (V' : Rep.{0} R' H) (w : V →ₛₗ[φ] V') : Prop := ∃ c : indSub 𝔅 V →ₛₗ[φ] indSub 𝔅' V', IsBC c ∧ ∀ f a, (c f).1 a = w (f.1 a)

theorem IsInducedBaseChange.free {V V' w} (h : IsInducedBaseChange (φ := φ) 𝔅 𝔅' V V' w) : Module.Free R (indSub 𝔅 V) := let ⟨_, ⟨_, b, _⟩, _⟩ := h; .of_basis b

theorem isAt_baseChange {V V'} (w : Semi (G := GA K N) φ V V') (b : IsBC w.f) (h : IsAt S V) : IsAt S V' :=
  ⟨(univ_of_isBaseChange b).mem ⟨⟨⟨{v | ∀ᶠ g in nhds 1, V'.ρ g v = v}, fun a b => (Filter.Eventually.and a b).mono (by simp +contextual)⟩, by simp⟩,
      fun _ _ a => Filter.Eventually.mono a (by simp +contextual)⟩ fun v => (h.1 v).mono fun g e => by rw [← w.eqv, e],
    fun g => LinearMap.ext ((univ_of_isBaseChange b).ext _ _ fun v => by rw [← w.eqv, ← w.eqv, h.2])⟩

theorem isInducedBaseChange_idRel {V V'} (w : Semi φ V V') (b : IsBC w.f) (h : IsAt S V) : IsInducedBaseChange (idRel N R S) (idRel N R' S) V V' w.f := by
  obtain ⟨E, e⟩ := ExactFreeChains.exists_id h
  obtain ⟨E', e'⟩ := ExactFreeChains.exists_id (isAt_baseChange w b h)
  obtain ⟨c, b, k⟩ := exists_isBC_of_linearEquiv b E E'
  exact ⟨c, b, E.surjective.forall.2 fun v a => by rw [k, e, e', w.eqv]⟩

theorem sq_on (C : X.Coef N R S) (C' : X.Coef N R' S) (w : C.W →ₛₗ[φ] C'.W) (ch : IsChange w (ExactFreeChains.sy C) (ExactFreeChains.sy C')) (m)
    (e : Val (ExactFreeChains.dg C) (ExactFreeChains.dg C') (change w (ExactFreeChains.sy C) (ExactFreeChains.sy C')) m) (T : Oper N R X S) : m.IsCommutingSemilinearSquare m (T.on C.π C.A) ((T.push φ S).on C'.π C'.A) := by
  have := e.sq e (T.isHom_zero_operator_ch C) ((T.push φ S).isHom_zero_operator_ch C') (T.ov_ch_push_ch φ subset_rfl C C' w ch)
  rw [Oper.toHom_chainMap, Oper.toHom_chainMap] at this
  rw [Oper.on, Oper.on, dif_pos C.supp, dif_pos C'.supp]; exact this

section
variable (hA : A = ∅ ∨ A = .univ) (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (off' : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅')
include hA

theorem isSupp_of : X.IsSupp S A := by obtain rfl | rfl := hA <;> exact fun _ m _ _ => m

theorem null_cases (P : Submodule R (GA K N → W)) (P' : Submodule R' (GA K N → W')) (s) : (X.sys P A).null s = ⊤ ∨ (X.sys P' A).null s = ⊥ := by
  have k (I J) (m : I ∈ A) : J ∈ A := by obtain rfl | rfl := hA <;> exact m
  exact (em' (X.alive A s).Nonempty).imp (fun n => top_unique fun f _ => mem_vanish.2 fun a m => (n ⟨a, m⟩).elim)
    fun ⟨a, m⟩ => bot_unique fun f z => funext fun x => mem_vanish.1 z x fun F sh => (m F sh).imp_right (.imp_right (k _ _))

include off off'

theorem IsInducedBaseChange.isChange {V V' w} (h : IsInducedBaseChange (φ := φ) 𝔅 𝔅' V V' w) :
    IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) ∧ Univ (change w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A)) := by
  have k := isFunctionBaseChange_sum (w := w) QuotientGroup.mk (indSub 𝔅 V) _ (indSub 𝔅' V') _ h (ExactFreeChains.exists_lattices p V off) (ExactFreeChains.exists_lattices p V' off')
  have ch : IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) :=
    ⟨rfl, fun _ _ => rfl, fun _ f m => k.mem m, fun _ f z => mem_vanish.2 fun a m => by simp [mem_vanish.1 z a m]⟩
  exact ⟨ch, univ_change X.valid_sys X.valid_sys ch (null_cases X hA _ _) fun _ => k⟩

theorem IsInducedBaseChange.exists_chains {V V' w} (h : IsInducedBaseChange (φ := φ) 𝔅 𝔅' V V' w) : ∃ m : SemilinearChainMap₂ φ ((chains X S 𝔅 A).obj V) ((chains X S 𝔅' A).obj V'), m.IsUniversalChainMap ∧
    (∀ T : Oper N R X S, m.IsCommutingSemilinearSquare m ((T.nat 𝔅 A).app V) (((T.push φ S).nat 𝔅' A).app V')) ∧ IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) ∧
    Val X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (change w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A)) m := by
  obtain ⟨ch, U⟩ := h.isChange X hA off off'
  obtain ⟨m, U, e⟩ := exists_sc X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (ch.isHom X.valid_sys X.valid_sys) U
  exact ⟨m, U, sq_on X ⟨V, indSub 𝔅 V, A, isSupp_of X hA⟩ ⟨V', indSub 𝔅' V', A, isSupp_of X hA⟩ w ch m e, ch, e⟩

theorem isOver_tot [IsSt p R] (un : ∀ b ∈ 𝔅, IsUnit b.2.2) {V V'} (b : ComplexBaseChangeData φ V V') (h : ∀ a, IsInducedBaseChange 𝔅 𝔅' _ _ (b.η a).f) {top} (z : ∀ a > top, Limits.IsZero (V.X a))
    (f : ι → (V ⟶ V)) (f' : ι → (V' ⟶ V')) (c : ∀ a, Comm b b (f a) (f' a)) :
    IsOver φ top ((tot (chains X S 𝔅 A)).obj V) ((tot (chains X S 𝔅' A)).obj V')
      (Sum.elim (fun T : Oper N R X S => (totMap (T.nat 𝔅 A)).app V) fun a => (tot _).map (f a))
      (Sum.elim (fun T => (totMap ((T.push φ S).nat 𝔅' A)).app V') fun a => (tot _).map (f' a)) := by
  choose m U op ch e using fun a => (h a).exists_chains X hA off off'
  have nat (i j) (g : V.X i ⟶ V.X j) (g' : V'.X i ⟶ V'.X j) (k : ∀ v, (b.η j).f (g.hom v) = g'.hom ((b.η i).f v)) :
      (m i).IsCommutingSemilinearSquare (m j) ((chains X S 𝔅 A).map g) ((chains X S 𝔅' A).map g') := by
    have G := isMap_sysOf X S 𝔅 g (le_refl A)
    have G' := isMap_sysOf X S 𝔅' g' (le_refl A)
    have key (x) : (sysOf X S 𝔅' _ A).map (sysOf X S 𝔅' _ A) id (g'.hom ∘ ·) (change (b.η i).f (sysOf X S 𝔅 _ A) _ x) =
        change (b.η j).f (sysOf X S 𝔅 _ A) _ (Sys.map _ _ id (g.hom ∘ ·) x) := by
      induction x using Sys.Ch.ind' with
      | zero => simp only [map_zero]
      | add x y a b => simp only [map_add, a, b]
      | of s ne f m =>
        rw [(ch i).of m, G.map_of m, G'.map_of ((ch i).sub s f m), (ch j).of (G.sub s ne f m)]
        exact congrArg _ (funext fun a => (k (f a)).symm)
    exact (e i).sq (e j) (isHom_sysOf X S 𝔅 g le_rfl) (isHom_sysOf X S 𝔅' g' le_rfl) key
  obtain ⟨M, U, h₁, h₂⟩ := exists_tot V V' m (fun a => (U a).univ) fun i j => nat i j _ _ (b.d i j)
  refine ⟨⟨projective_tot fun a => ExactFreeChains.free_chains X off un (h a).free, fun j l => ModuleCat.subsingleton_of_isZero (isZero_tot fun a b e => ?_)⟩, M, U,
    Sum.rec (fun T => h₁ _ _ (op · T)) fun a => h₂ _ _ fun i => nat i i _ _ (c a i)⟩
  by_cases k : a > top
  exacts [Tot.isZero_obj (z a k), ModuleCat.isZero_iff_subsingleton.2 (ExactFreeChains.nonpos X (indSub 𝔅 (V.X a)) b (by omega))]
end

theorem isOver_ps [IsSt p R] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] (hA : A = ∅ ∨ A = .univ) {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* R'ˣ}
    (h : IsChar p S δ) (e : ∀ i a, δ' i (part S a) = φ (δ i (part S a))) :
    IsOver φ 0 (functionChainComplex X S (X.principalSeriesAt R S δ) A) (functionChainComplex X S (X.principalSeriesAt R' S δ') A) (fun T : Oper N R X S => T.on _ _) fun T => (T.push φ S).on _ _ := by
  obtain ⟨w, k⟩ := principalSeries_baseChange X h.lev.1 h.nil h.smooth φ e
  have I : IsInducedBaseChange (psRel X S δ) (psRel X S δ') (.trivial R Unit R) (.trivial R' Unit R') φ.toSemilinearMap := ⟨w.f, k⟩
  obtain ⟨m, U, op, -⟩ := I.exists_chains X hA (ExactFreeChains.off_ps X δ) (ExactFreeChains.off_ps X δ')
  obtain ⟨E, c⟩ := chains_ps (X := X) (S := S) (A := A) (W := R) (δ := δ)
  obtain ⟨E', c'⟩ := chains_ps (X := X) (S := S) (A := A) (W := R') (δ := δ')
  exact .congr ⟨⟨fun j => @Module.Projective.of_free _ _ _ _ _ (ExactFreeChains.free_chains X (ExactFreeChains.off_ps X δ) (fun _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) I.free j),
    ExactFreeChains.nonpos X _⟩, m, U.univ, op⟩ E E' c fun _ => c' _

abbrev wh (V : RepCochainComplex R H) {M : Rep.{0} R H} (t : M ⟶ M) : (onComplexes (tensorRight M)).obj V ⟶ (onComplexes (tensorRight M)).obj V :=
  (NatTrans.mapHomologicalComplex ((tensoringRight _).map t) _).app V

theorem tensor_sq {P P' : Type} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R' P'] {u : M →ₛₗ[φ] M'} {v : P →ₛₗ[φ] P'} {w : W →ₛₗ[φ] W'}
    {a : M →ₗ[R] P} {a' : M' →ₗ[R'] P'} {b : W →ₗ[R] W} {b' : W' →ₗ[R'] W'} (h : ∀ x, v (a x) = a' (u x)) (k : ∀ x, w (b x) = b' (w x)) (x) :
    TensorProduct.map v w (TensorProduct.map a b x) = TensorProduct.map a' b' (TensorProduct.map u w x) := by induction x <;> simp [*]

theorem semi_tensor {V V' M M'} (v : Semi (G := H) φ V V') (w : Semi φ M M') (hv : IsBC v.f) (hw : IsBC w.f) :
    ∃ u : Semi φ (V ⊗ M) (V' ⊗ M'), IsBC u.f ∧ u.f = TensorProduct.map v.f w.f := by
  obtain ⟨_, a, a', e⟩ := hv
  obtain ⟨_, b, b', k⟩ := hw
  have : IsBC (TensorProduct.map v.f w.f) := ⟨_, a.tensorProduct b, a'.tensorProduct b', by simp [e, k]⟩
  exact ⟨⟨TensorProduct.map v.f w.f, fun g => tensor_sq (v.eqv g) (w.eqv g)⟩, this, rfl⟩

theorem baseChange_tensor₂ {V V' M M'} (b : ComplexBaseChangeData (G := H) φ V V') (w : Semi φ M M') (h : IsBC w.f) :
    ∃ c : ComplexBaseChangeData φ ((onComplexes (tensorRight M)).obj V) ((onComplexes (tensorRight M')).obj V'), ∀ (t : M ⟶ M) (t' : M' ⟶ M'), (∀ x, w.f (t.hom x) = t'.hom (w.f x)) →
      Comm c c (wh V t) (wh V' t') := by
  choose u k e using fun i => semi_tensor (b.η i) w (b.bc i) h
  refine ⟨⟨u, fun i j => ?_, k⟩, fun t t' c i => ?_⟩
  · have := tensor_sq (a := (V.d i j).hom.toLinearMap) (a' := (V'.d i j).hom.toLinearMap) (b := .id) (b' := .id) (w := w.f) (b.d i j) fun _ => rfl
    rw [← e, ← e] at this; exact this
  · have := tensor_sq (a := .id) (a' := .id) (b := t.hom.toLinearMap) (b' := t'.hom.toLinearMap) (u := (b.η i).f) (v := (b.η i).f) (fun _ => rfl) c
    rw [← e] at this; exact this

theorem comm_sub {V V'} {b : ComplexBaseChangeData (G := H) φ V V'} {f f'} (h : Comm b b f f') (r : R) : Comm b b (f - r • 𝟙 _) (f' - φ r • 𝟙 _) := fun i v =>
  ((b.η i).f.map_sub ((f.f i).hom v) (r • v)).trans (congrArg₂ (· - ·) (h i v) ((b.η i).f.map_smulₛₗ r v))

theorem nonempty_baseChange_kos [Fintype ι] {Z : Kos ι (Rep.{0} R H)} {Z' : Kos ι (Rep.{0} R' H)} (b : ComplexBaseChangeData φ Z.C Z'.C) (h : ∀ a, Comm b b (Z.U a) (Z'.U a)) :
    Nonempty (ComplexBaseChangeData φ (kos.obj Z) (kos.obj Z')) := (An.KosBC.Pair.kos (f := 𝟙 Z) (f' := 𝟙 Z') ⟨b, b, h, h, fun _ _ => rfl⟩).nonempty

variable (S) in
def Below (top : ℤ) (V : RepCochainComplex R (GA K N)) : Prop := (∀ a, IsAt S (V.X a)) ∧ ∀ a > top, Limits.IsZero (V.X a)

theorem Below.cone {top} {V : RepCochainComplex R (GA K N)} (h : Below S top V) (f : V ⟶ V) : Below S top (CochainComplex.mappingCone f) := by
  refine ⟨fun a => ⟨(An.KosBC.E f a).surjective.forall.2 fun v => ?_, fun g => LinearMap.ext ((An.KosBC.E f a).surjective.forall.2 fun v => ?_)⟩,
    fun a l => (CochainComplex.mappingCone.isZero_X_iff f a).2 ⟨h.2 _ (by omega), h.2 a l⟩⟩
  · filter_upwards [(h.1 _).1 v.1, (h.1 _).1 v.2] with g a b
    rw [An.KosBC.ρ_E, a, b]
  · simp only [An.KosBC.ρ_E, (h.1 _).2]

theorem Below.cones {top} {Z : Kos ι (Rep.{0} R (GA K N))} (h : Below S top Z.C) : ∀ l, Below S top ((Kos.cones l).obj Z).C
  | [] => h
  | _ :: l => (h.cones l).cone _

end ArtinAllFields.EF.Sh.PatchedBaseChange
