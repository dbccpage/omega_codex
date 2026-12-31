import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.SubquotientLemmas

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
namespace Ov
variable {F k B G : Type} [CommRing F] [CommRing k] [Fintype B] [DecidableEq B] [Group G] (M : FiniteLengthSystem.{0} F) (r : k →+* Matrix B B F)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def W (_ : k →+* Matrix B B F) : Type := B → M.W
instance : AddCommGroup (W M r) := Pi.addCommGroup
instance : Module k (W M r) where
  smul c x := act M.W (r c) x
  one_smul x := by change act M.W (r 1) x = x; rw [map_one, act_one_eq]; rfl
  mul_smul c d x := by change act M.W (r _) x = act M.W (r c) (act M.W (r d) x); rw [map_mul, act_mul_eq]; rfl
  smul_zero c := map_zero (act M.W (r c))
  smul_add c := map_add (act M.W (r c))
  add_smul c d x := by change act M.W (r _) x = _; rw [map_add, act_add_eq]; rfl
  zero_smul x := by change act M.W (r 0) x = 0; rw [map_zero, act_zero_eq]; rfl
def mm (θ : Matrix κ ι k) : Matrix (κ × B) (ι × B) F := fun p q => r (θ p.1 q.1) p.2 q.2
variable {M r}
def un : (ι → W M r) ≃+ (ι × B → M.W) := ⟨⟨fun x p => x p.1 p.2, fun x i c => x (i, c), fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
omit [Fintype κ] in
theorem uncurry_act (θ : Matrix κ ι k) (x) : un (act (W M r) θ x) = act M.W (mm r θ) (un x) := funext fun p => by
  rw [act_apply, Fintype.sum_prod_type]
  exact Finset.sum_apply p.2 _ fun i => act M.W (r (θ p.1 i)) (x i)
variable (M r)
def D (ι : Type) : Set (Submodule k (ι → W M r)) := {A | ∃ S : M.Sub (ι × B), ∀ x, x ∈ A ↔ un x ∈ S.1}
variable {M r} {A A' : Submodule k (ι → W M r)} {S S' : M.Sub (ι × B)}
theorem mem_bot_iff_uncurry_mem_bot (x) : x ∈ (⊥ : Submodule k (ι → W M r)) ↔ un x ∈ (⊥ : M.Sub (ι × B)).1 := by
  rw [Sub.coe_bot, Submodule.mem_bot, Submodule.mem_bot, AddEquiv.map_eq_zero_iff]
theorem mem_sup_iff_of_mem_iff (h : ∀ x, x ∈ A ↔ un x ∈ S.1) (h' : ∀ x, x ∈ A' ↔ un x ∈ S'.1) (x) : x ∈ A ⊔ A' ↔ un x ∈ (S ⊔ S').1 := by
  simp only [Sub.coe_sup, Submodule.mem_sup, h, h', (un (M := M) (r := r)).surjective.exists, ← map_add, un.apply_eq_iff_eq]
theorem mmap (t : Matrix κ ι k) (h : ∀ x, x ∈ A ↔ un x ∈ S.1) (x) : x ∈ A.map (act _ t) ↔ un x ∈ (S.map (mm r t)).1 := by
  simp only [Sub.mem_map, Submodule.mem_map, h, (un (M := M) (r := r)).surjective.exists, ← uncurry_act, un.apply_eq_iff_eq]
theorem mem_comap_iff_of_mem_iff (t : Matrix ι κ k) (h : ∀ x, x ∈ A ↔ un x ∈ S.1) (x) : x ∈ A.comap (act _ t) ↔ un x ∈ (S.comap (mm r t)).1 := by
  simp only [Sub.mem_comap, Submodule.mem_comap, h, uncurry_act]
variable (M r) in
@[reducible] def P : PP.{0} k := PP.of (W M r) (D M r)
  { bot_mem := fun _ _ => ⟨⊥, mem_bot_iff_uncurry_mem_bot⟩
    inf_mem := fun ⟨S, h⟩ ⟨S', h'⟩ => ⟨S ⊓ S', fun x => and_congr (h x) (h' x)⟩
    sup_mem := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mem_sup_iff_of_mem_iff h h'⟩
    map_mem := fun t _ ⟨_, h⟩ => ⟨_, mmap t h⟩
    comap_mem := fun t _ ⟨_, h⟩ => ⟨_, mem_comap_iff_of_mem_iff t h⟩ }
def ep (A : (P M r).Sub ι) : M.Sub (ι × B) := A.2.choose
omit [Fintype ι] in
theorem mem_iff_mem_underlying (A : (P M r).Sub ι) (x : ι → W M r) : x ∈ A.1 ↔ un x ∈ (ep A).1 := A.2.choose_spec x
theorem underlyingSub_eq_of_mem_iff {A : (P M r).Sub ι} (h : ∀ x : ι → W M r, x ∈ A.1 ↔ un x ∈ S.1) : ep A = S :=
  Sub.ext ((un (M := M) (r := r)).surjective.forall.2 fun x => (mem_iff_mem_underlying A x).symm.trans (h x))
theorem underlyingSub_le_iff {A A' : (P M r).Sub ι} : ep A ≤ ep A' ↔ A ≤ A' :=
  ⟨fun h x a => (mem_iff_mem_underlying _ x).2 (h ((mem_iff_mem_underlying _ x).1 a)), fun h => (un (M := M) (r := r)).surjective.forall.2 fun x a => (mem_iff_mem_underlying _ x).1 (h ((mem_iff_mem_underlying _ x).2 a))⟩
theorem underlyingSub_injective {A A' : (P M r).Sub ι} (h : ep A = ep A') : A = A' := le_antisymm (underlyingSub_le_iff.1 h.le) (underlyingSub_le_iff.1 h.ge)
theorem underlying_map_matrix (t : Matrix κ ι k) (A : (P M r).Sub ι) : ep (A.map t) = (ep A).map (mm r t) := underlyingSub_eq_of_mem_iff (mmap t (mem_iff_mem_underlying A))
theorem underlying_comap_matrix (t : Matrix ι κ k) (A : (P M r).Sub ι) : ep (A.comap t) = (ep A).comap (mm r t) := underlyingSub_eq_of_mem_iff (mem_comap_iff_of_mem_iff t (mem_iff_mem_underlying A))
def ε (ι : Type) [Fintype ι] : BoundedLatticeHom ((P M r).Sub ι) (M.Sub (ι × B)) :=
  ⟨⟨⟨ep, fun A A' => underlyingSub_eq_of_mem_iff (mem_sup_iff_of_mem_iff (mem_iff_mem_underlying A) (mem_iff_mem_underlying A'))⟩, fun A A' => underlyingSub_eq_of_mem_iff fun x => and_congr (mem_iff_mem_underlying A x) (mem_iff_mem_underlying A' x)⟩,
    underlyingSub_eq_of_mem_iff fun _ => Iff.rfl, underlyingSub_eq_of_mem_iff mem_bot_iff_uncurry_mem_bot⟩
variable (r) in
def Stb (S : M.Sub (ι × B)) : Prop := ∀ c : k, S.map (mm r (diagonal fun _ : ι => c)) ≤ S
theorem act_diagonal_eq_smul (c : k) (x : ι → W M r) : act _ (diagonal fun _ : ι => c) x = c • x := by ext i; simp [act_apply, diagonal_apply, ite_smul]
theorem underlyingSub_stable (A : (P M r).Sub ι) : Stb r (ep A) := fun c => (underlying_map_matrix _ A).ge.trans (underlyingSub_le_iff.2 (by
  rintro _ ⟨x, h, rfl⟩; exact act_diagonal_eq_smul c x ▸ A.1.smul_mem c h))
def lift (h : Stb r S) : (P M r).Sub ι :=
  ⟨⟨S.1.toAddSubmonoid.comap (un (M := M) (r := r)), fun c x a => h c ⟨_, a, by rw [← uncurry_act, act_diagonal_eq_smul]⟩⟩, S, fun _ => Iff.rfl⟩
theorem underlying_lift_of_stable (h : Stb r S) : ep (lift h) = S := underlyingSub_eq_of_mem_iff fun _ => Iff.rfl
variable (M r)
theorem pre : IsPreLen (P M r) fun A A' => M.rel (ep A) (ep A') where
  rel_of_le h := M.rel_of_le (underlyingSub_le_iff.2 h)
  rel_inf A A' := (congrArg _ (InfHomClass.map_inf (ε _) A A')).trans (M.rel_inf _ _)
  rel_add h h' := M.rel_add (underlyingSub_le_iff.2 h) (underlyingSub_le_iff.2 h')
  rel_map t A A' := by
    rw [underlying_comap_matrix, ← M.rel_map, ← underlying_map_matrix]; exact congrArg (M.rel · _) (SupHomClass.map_sup (ε _) _ A')
def L₀ : FiniteLengthSystem.{0} k := FiniteLengthSystem.of (PreLen.of _ _ (pre M r))
  { strict := fun e => underlyingSub_le_iff.1 (M.strict e)
    complete := PreLen.complete_of_lim fun ι _ A hA => by
      obtain ⟨S, hS⟩ := M.complete.exists_lim (fun n => ep (A n)) hA
      have s : Stb r S := fun c => M.strict (le_zero_iff.1 (ge_of_tendsto' hS fun n => (M.rel_triangle _ (ep (A n)) S).trans (by
        rw [add_comm]
        exact add_le_add le_rfl ((M.toPreLen.rel_anti_right _ (underlyingSub_stable (A n) c)).trans (M.rel_map_le _ _ _)))))
      exact ⟨lift s, by rw [← underlying_lift_of_stable s] at hS; exact hS⟩
    fin := rel_ne_top _ _ }
variable [Nonempty B]
def L : FiniteLengthSystem.{0} k := (L₀ M r).rescale (card B : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 card_ne_zero))
variable {M r}
theorem length_underlying (A : (L M r).Sub ι) : lg (ep A) = card B * lg A := by
  rw [show lg A = _ from length_rescale₂ (L₀ M r) _ _ A, NNReal.coe_inv, NNReal.coe_natCast, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 card_ne_zero)]
  exact congrArg (fun X => (M.rel _ X).toReal) (ε ι).map_bot'.symm
theorem length_eq_of_underlyingSub {A : (L M r).Sub ι} {c : ℝ} (h : lg (ep A) = card B * c) : lg A = c :=
  mul_left_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero) ((length_underlying A).symm.trans h)
theorem mass_L : (L M r).mass = M.mass := length_eq_of_underlyingSub ((congrArg lg (ε Unit).map_top').trans (by rw [length_top_eq]; simp))
def mv (a : FiniteLengthSystem.Act G M) (g : G) (A : (P M r).Sub ι) : (P M r).Sub ι :=
  lift (S := rnR a g (ep A)) fun c => (Hom.app_map _ _ _).ge.trans (Hom.mono _ (underlyingSub_stable A c))
omit [Nonempty B] in
theorem underlying_groupAction (a : FiniteLengthSystem.Act G M) (g : G) (A : (P M r).Sub ι) : ε ι (mv a g A) = rnR a g (ε ι A) := underlying_lift_of_stable _
variable (r) in
def act' (a : FiniteLengthSystem.Act G M) : FiniteLengthSystem.Act G (L M r) where
  hom g := show (P M r).Hom (P M r) from
    { app := fun ι _ => ⟨⟨⟨mv a g, fun A A' => underlyingSub_injective (show ε ι _ = ε ι _ by simp only [SupHomClass.map_sup, underlying_groupAction])⟩,
        fun A A' => underlyingSub_injective (show ε ι (mv a g _) = ε ι (mv a g _ ⊓ mv a g _) by simp only [InfHomClass.map_inf, underlying_groupAction])⟩,
        underlyingSub_injective (show ε ι (mv a g _) = ε ι _ by simp only [underlying_groupAction, TopHomClass.map_top]),
        underlyingSub_injective (show ε ι (mv a g _) = ε ι _ by simp only [underlying_groupAction, BotHomClass.map_bot])⟩
      app_map := fun t A => underlyingSub_injective ((underlying_groupAction a g _).trans ((congrArg _ (underlying_map_matrix t A)).trans ((Hom.app_map _ _ _).trans
        ((underlying_map_matrix t _).trans (congrArg _ (underlying_groupAction a g A))).symm)))
      app_comap := fun t A => underlyingSub_injective ((underlying_groupAction a g _).trans ((congrArg _ (underlying_comap_matrix t A)).trans ((Hom.app_comap _ _ _).trans
        ((underlying_comap_matrix t _).trans (congrArg _ (underlying_groupAction a g A))).symm))) }
  one _ _ A := underlyingSub_injective ((underlying_groupAction a 1 A).trans (a.one _ _))
  mul g h _ _ A := underlyingSub_injective ((underlying_groupAction a _ A).trans ((a.mul _ _ _ _).trans ((underlying_groupAction a g _).trans (congrArg _ (underlying_groupAction a h A))).symm))
  lg g _ _ A := length_eq_of_underlyingSub ((congrArg lg (underlying_groupAction a g A)).trans ((a.lg _ _ _).trans (length_underlying A)))
omit [Nonempty B] in
def up₀ (U : M.Sub Unit) : (P M r).Sub Unit := lift (S := U.pow _) fun _ => Sub.map_pow_le _ _
omit [Nonempty B] in
theorem underlying_extension_unit (U : M.Sub Unit) : ε Unit (up₀ (r := r) U) = U.pow _ := underlying_lift_of_stable _
def up : BoundedLatticeHom (M.Sub Unit) ((P M r).Sub Unit) :=
  ⟨⟨⟨up₀, fun A A' => underlyingSub_injective (show ε _ _ = ε _ _ by simp only [SupHomClass.map_sup, underlying_extension_unit, Sub.pow_sup])⟩,
    fun A A' => underlyingSub_injective (show ε _ (up₀ _) = ε _ (up₀ _ ⊓ up₀ _) by simp only [InfHomClass.map_inf, underlying_extension_unit, Sub.pow_inf])⟩,
    underlyingSub_injective (show ε _ (up₀ _) = ε _ _ by simp only [underlying_extension_unit, TopHomClass.map_top, Sub.pow_top]),
    underlyingSub_injective (show ε _ (up₀ _) = ε _ _ by simp only [underlying_extension_unit, BotHomClass.map_bot, Sub.pow_bot])⟩
end Ov
theorem nonempty_module_of_leveledPartitionModel {F k : Type} [Field F] [Field k] (W : LeveledPartitionPartyModel F) (ρ : FieldMatrixRepresentation F k) : Nonempty (StableSubobjectModule W ρ) := ⟨{
  M := Ov.L W.M ρ.r, mass := Ov.mass_L.trans W.mass, a := Ov.act' ρ.r ⟨W.act, W.act_length⟩, ε := Ov.ε, length_eq_card_mul_length := fun _ _ => Ov.length_underlying
  range := fun _ _ => Set.ext fun _ => ⟨fun ⟨A, e⟩ => e ▸ Ov.underlyingSub_stable A, fun h => ⟨_, Ov.underlying_lift_of_stable h⟩⟩
  ε_map := Ov.underlying_map_matrix, ε_comap := Ov.underlying_comap_matrix, ε_act := fun _ _ => Ov.underlying_groupAction ⟨W.act, W.act_length⟩, up := Ov.up, ε_up := Ov.underlying_extension_unit
  rank := fun {ι κ _ _} θ => (Ov.length_eq_of_underlyingSub ((congrArg lg ((Ov.underlying_map_matrix θ _).trans (congrArg _ (Ov.ε ι).map_top'))).trans (by
    have a := ρ.length_map_le_rank_mul (W := W) θ ⊤
    have c := ρ.subobject_length_le_map_add_corank (W := W) θ ⊤
    rw [length_top_eq, W.mass, card_prod, Nat.cast_mul] at c
    change lg (Sub.map (ρ.m θ) ⊤ : W.M.Sub _) = _
    linarith))).symm }⟩

end JetModuleSystems
