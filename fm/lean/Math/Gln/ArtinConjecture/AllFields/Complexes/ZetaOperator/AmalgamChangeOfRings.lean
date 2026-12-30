import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamChainMap
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.HyperplaneChart
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.BocksteinCap
open Matrix Ch ArtinAllFields.Cx AmalgamFibre
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {τ : Chr q K} {a : GA K n × GA K 1} {T : Set (Fin (n + 1))} {f : GA K n → H.W}

theorem eps_up (P : Set (Pl K)) (x) : (eps p P (Cyc R q) x).val = algebraMap R _ (eps p P R x).val :=
  IsScalarTower.algebraMap_apply ℤ_[p] R _ _

theorem univ_val (x) : (univ R τ x).val = MonoidAlgebra.of R _ (τ x) := rfl
theorem aug_of (g) : Cyc.aug R q (MonoidAlgebra.of R _ g) = 1 := by simp [Cyc.aug]

theorem aug_char (P : Set (Pl K)) (x) :
    Cyc.aug R q ((univ R τ * eps p P (Cyc R q) ^ n)⁻¹ x).val = ((1 * eps p P R ^ n : (Af K)ˣ →* Rˣ)⁻¹ x).val := by
  rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ← map_inv, ← map_inv]
  generalize x⁻¹ = y
  simp [univ_val, aug_of, eps_up, -MonoidAlgebra.of_apply, -MonoidAlgebra.coe_algebraMap]

theorem wt_up (m : GeneralLinearOver K n × GeneralLinearOver K 1) :
    wt X S (univ R τ) m = MonoidAlgebra.of R _ (τ (toH S m.2)) * algebraMap R _ (wt (R := R) X S 1 m) := by
  rw [wt, wt, eps_up, MonoidHom.one_apply, Units.val_one, one_mul]; rfl

theorem aug_wt (m : GeneralLinearOver K n × GeneralLinearOver K 1) : Cyc.aug R q (wt X S (univ R τ) m) = wt X S 1 m := by
  rw [wt_up, map_mul, aug_of, one_mul, AlgHom.commutes]; rfl

@[simp] theorem down_up (w : H.W) : H.augmentationCoefficientMap q (H.upW q w) = w := show Cyc.aug R q 1 • w = w by simp

section
variable {R R' W W' Y : Type} [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {φ : R →+* R'}
  (w : W →ₛₗ[φ] W')

variable (Y) in
def post : (Y → W) →ₛₗ[φ] Y → W' := ⟨⟨(w ∘ ·), fun _ _ => funext fun _ => w.map_add _ _⟩, fun _ _ => funext fun _ => w.map_smulₛₗ _ _⟩

theorem span_comp {B : Set (Y → W)} {N : Submodule R' (Y → W')} {f} (m : f ∈ Submodule.span R B) (h : ∀ f ∈ B, w ∘ f ∈ N) : w ∘ f ∈ N :=
  (Submodule.span_le (p := N.comap (post Y w))).2 h m

theorem ite_comp {c : Prop} {M : Submodule R (Y → W)} {N : Submodule R' (Y → W')} {f} (m : f ∈ if c then M else ⊥) (h : f ∈ M → w ∘ f ∈ N) :
    w ∘ f ∈ if c then N else ⊥ := by
  split_ifs at m ⊢
  exacts [h m, (congrArg (post Y w) m).trans (map_zero _)]

theorem vanish_comp {Z : Set Y} {f} (m : f ∈ vanish R W Z) : w ∘ f ∈ vanish R' W' Z := fun y h => (congrArg w (m y h)).trans w.map_zero

theorem coef_comp {U} {π : Submodule R (GA K n → W)} {π' : Submodule R' (GA K n → W')} {f} (m : f ∈ coef S U π) (h : ∀ f ∈ π, w ∘ f ∈ π') :
    w ∘ f ∈ coef S U π' := by
  obtain ⟨a, b, c, C, k, e⟩ := m
  exact ⟨fun x => h _ (a x), fun u m x => congrArg w (b u m x), c.mono fun _ c x => congrArg w (c x), C, k,
    fun x m => (congrArg w (e x m)).trans w.map_zero⟩

theorem ringHom_comp_mem_sch (φ : R →+* R') {f} (m : f ∈ schwartzOnComponents n R S) : φ ∘ f ∈ schwartzOnComponents n R' S :=
  span_comp φ.toSemilinearMap m fun _ ⟨U, t, e⟩ => Submodule.subset_span ⟨U, t, funext fun _ => by simp [e]⟩
end

theorem up_mem (m : f ∈ H.π) : H.upW q ∘ f ∈ (H.ext q).π := Submodule.subset_span (M := GA K n → Cyc R q ⊗[R] H.W) ⟨f, m, rfl⟩

theorem down_mem {f} (m : f ∈ (H.ext q).π) : H.augmentationCoefficientMap q ∘ f ∈ H.π := span_comp (H.augmentationCoefficientMap q) m <| by
  rintro _ ⟨f, m, rfl⟩
  exact Set.mem_of_eq_of_mem (funext fun x => down_up (q := q) (f x)) m

theorem atLat_up (m : f ∈ H.atLat a) : H.upW q ∘ f ∈ (H.ext q).atLat a := ⟨coef_comp _ m.1 fun _ => up_mem, vanish_comp _ m.2⟩
theorem atLat_down {f} (m : f ∈ (H.ext q).atLat a) : H.augmentationCoefficientMap q ∘ f ∈ H.atLat a := ⟨coef_comp _ m.1 fun _ => down_mem, vanish_comp _ m.2⟩

theorem admissible_ext_univ [NeZero q] (h : H.Ok 1) (sm : IsLocallyConstant (τ ∘ part S)) : (H.ext q).Ok (univ R τ) := by
  refine ⟨⟨h.lev, by simpa only [map_natCast] using h.nil.map (algebraMap R (Cyc R q)), fun _ => ?_⟩, h.pos, h.proper, h.cut.imp ?_ id⟩
  · exact .desc _ Units.val (sm.comp (MonoidAlgebra.of R _)) Units.val_injective
  rintro ⟨δ, e⟩
  let ι := Units.map (algebraMap R (Cyc R q)).toMonoidHom
  have w (t) : X.wt S (fun i => ι.comp (δ i)) t = ι (X.wt S δ t) := by
    have (P : Set (Pl K)) (x) : eps p P (Cyc R q) x = ι (eps p P R x) := Units.ext (eps_up P x)
    simp [Side.wt, this]
  refine ⟨fun i => ι.comp (δ i), le_antisymm (Submodule.span_le.2 ?_) fun f m => ?_⟩
  · rintro _ ⟨f, m, rfl⟩ b t k x
    rw [w]
    exact (congrArg (H.upW q) (e.le m b t k x)).trans ((H.upW q).map_smulₛₗ _ _)
  · obtain ⟨β, c, sum, lin⟩ : ∃ (β : Multiplicative (ZMod q) → Cyc R q) (c : _ → (H.ext q).W → H.W), (∀ x, ∑ g, β g • H.upW q (c g x) = x) ∧
        ∀ g (r : R) x, c g (algebraMap R (Cyc R q) r • x) = r • c g x := by
      have β := MonoidAlgebra.basis (Multiplicative (ZMod q)) R
      let c (g) := TensorProduct.lift (LinearMap.lsmul R H.W ∘ₗ β.coord g)
      have (x : Cyc R q ⊗[R] H.W) : ∑ g, β g • (1 : Cyc R q) ⊗ₜ[R] c g x = x := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        induction x with
        | zero => simp
        | tmul x y => simp [c, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
        | add x y a b => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, a, b]
      have l (g) (r : R) (x) : c g (algebraMap R (Cyc R q) r • x) = r • c g x := by rw [algebraMap_smul, map_smul]
      exact ⟨β, fun g => c g, this, l⟩
    rw [show f = ∑ g, β g • (H.upW q ∘ fun x => c g (f x)) from funext fun x => by simp [sum]]
    exact sum_mem fun g _ => Submodule.smul_mem _ _ (up_mem (e.ge fun b t k x => by
      beta_reduce; rw [m b t k, w]; exact lin _ _ _))

theorem isChange_high (B) : IsChange (H.augmentationCoefficientMap q) ((H.ext q).high (univ R τ) B) (H.high 1 B) := by
  refine ⟨rfl, fun _ _ => rfl, fun _ _ m => coef_comp _ m fun f m x => ⟨fun w => congrArg (H.augmentationCoefficientMap q) ((m x).1 w), fun h => ?_, ?_⟩,
    fun _ _ m => vanish_comp _ m⟩
  · rw [← aug_char (τ := τ)]
    exact (congrArg (H.augmentationCoefficientMap q) ((m x).2.1 h)).trans ((H.augmentationCoefficientMap q).map_smulₛₗ _ _)
  · convert down_mem (m x).2.2 using 1
    funext g
    rw [Function.comp_apply, Function.comp_apply, LinearMap.map_smulₛₗ, eps_up]
    exact congrArg (· • _) ((Cyc.aug R q).commutes _).symm

theorem isChange_downW_ext_mir : IsChange (H.augmentationCoefficientMap q) ((H.ext q).mir (univ R τ) a T) (H.mir 1 a T) :=
  ⟨rfl, fun _ _ => funext fun _ => ((H.augmentationCoefficientMap q).map_smulₛₗ _ _).trans (congrArg (· • _) (aug_wt _)),
    fun _ _ m => ite_comp _ m fun m => span_comp _ m fun _ ⟨_, m, _, k, e⟩ => Submodule.subset_span
      ⟨_, atLat_down m, _, ringHom_comp_mem_sch (Cyc.aug R q).toRingHom k, e ▸ funext fun _ => (H.augmentationCoefficientMap q).map_smulₛₗ _ _⟩, fun _ _ m => vanish_comp _ m⟩

theorem isChange_cover : IsChange (Cyc.aug R q).toRingHom.toSemilinearMap (cover X S (univ R τ) a T) (cover (R := R) X S 1 a T) :=
  ⟨rfl, fun _ _ => funext fun _ => (map_mul (Cyc.aug R q) _ _).trans (congrArg (· * _) (aug_wt _)),
    fun _ _ m => ite_comp _ m (ringHom_comp_mem_sch (Cyc.aug R q).toRingHom), fun _ _ m => vanish_comp _ m⟩

theorem sub_up {s F} (m : F ∈ (H.mir 1 a T).sub s) : H.upW q ∘ F ∈ ((H.ext q).mir (univ R τ) a T).sub s :=
  ite_comp _ m fun m => span_comp _ m fun _ ⟨_, m, _, k, e⟩ => Submodule.subset_span
    ⟨_, atLat_up m, _, ringHom_comp_mem_sch (algebraMap R (Cyc R q)) k, e ▸ funext fun _ => (H.upW q).map_smulₛₗ _ _⟩

theorem chart_sub {χ} (h : H.Ok χ) {s F} (m : F ∈ (H.mir χ a T).sub s) (w) :
    (chart X S χ a fun z => F (z.1, w + z.2)) ∈ coef S (cong p K _) (X.ind S H.π χ) :=
  ParabolicAmalgam.chart_mem h (ParabolicAmalgam.tens_shift ((ParabolicAmalgam.mem_sub.1 m).elim (· ▸ zero_mem _) (·.2)) w)

theorem chart_down (F) : H.augmentationCoefficientMap q ∘ chart X S (univ R τ) a F = chart (R := R) X S 1 a (H.augmentationCoefficientMap q ∘ F) := by
  funext x
  simp only [Function.comp_apply, chart]
  split_ifs
  · rw [LinearMap.map_smulₛₗ, Units.val_mul, Units.val_mul, RingHom.map_mul, eps_up]
    exact congrArg (· • _) (congrArg₂ (· * ·) (aug_char _ _) ((Cyc.aug R q).commutes _))
  · exact map_zero _

theorem red_mirrorChainMap [NeZero q] (h : H.Ok 1) (sm : IsLocallyConstant (τ ∘ part S)) (B x) :
    H.red τ B ((H.ext q).mirrorChainMap (univ R τ) a T _ x) = H.mirrorChainMap 1 a T _ (change (H.augmentationCoefficientMap q) _ (H.mir 1 a T) x) := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s F m =>
    rw [isChange_downW_ext_mir.of m, Hyp.mirrorChainMap, Hyp.mirrorChainMap, (isHom_mirrorChainMap (admissible_ext_univ h sm) a T B).1.desc_of m,
      (isHom_mirrorChainMap h a T B).1.desc_of (isChange_downW_ext_mir.sub _ _ m)]
    cases s
    · exact map_zero _
    · rw [highCo, highCo, Hyp.red, (isChange_high B).of (chart_sub (admissible_ext_univ h sm) m _), chart_down]; rfl

theorem change_pair {f} (m : f ∈ (H.ext q).atLat a) (x) :
    change (H.augmentationCoefficientMap q) _ (H.mir 1 a T) ((cover X S (univ R τ) a T).map ((H.ext q).mir (univ R τ) a T) id (fun φ z => φ z.2 • f z.1) x) =
      (cover X S 1 a T).map (H.mir 1 a T) id (fun φ z => φ z.2 • H.augmentationCoefficientMap q (f z.1)) (AmalgamFibre.red R X S a T τ x) := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s φ k =>
    rw [ParabolicAmalgam.tmul_of m k, isChange_downW_ext_mir.of (ParabolicAmalgam.tmul_mem m k), AmalgamFibre.red, isChange_cover.of k]
    exact .trans (congrArg _ (funext fun _ => (H.augmentationCoefficientMap q).map_smulₛₗ _ _)) (ParabolicAmalgam.tmul_of (atLat_down m) (isChange_cover.sub _ _ k)).symm

end ArtinAllFields.Zeta.BocksteinCap
