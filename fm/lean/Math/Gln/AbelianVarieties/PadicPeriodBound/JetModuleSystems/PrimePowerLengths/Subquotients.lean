import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
open scoped ENNReal
namespace Ww
variable {R O O' β : Type} [CommRing R] [CommRing O] [CommRing O'] [Fintype β] [DecidableEq β] (N : NormSys.{0} R) (r : O →+* Matrix β β R) (ρ : O →+* O')
def mm {ι κ : Type} (θ : Matrix κ ι O) : Matrix (κ × β) (ι × β) R := fun p q => r (θ p.1 q.1) p.2 q.2
structure Qd where
  A : N.toPP.Sub β
  K : N.toPP.Sub β
  le : K ≤ A
  surj : Function.Surjective ρ
  sc : ∀ c : R, ∃ a, r a = c • 1
  sA : ∀ a, A.map (r a) ≤ A
  sK : ∀ a, K.map (r a) ≤ K
  ker : ∀ a, ρ a = 0 → A.map (r a) ≤ K
  mA : ∀ ι [Fintype ι], A.rows ι ∈ N.L _
  mK : ∀ ι [Fintype ι], K.rows ι ∈ N.L _
variable {N r ρ} (D : Qd N r ρ) {ι κ : Type}
theorem rows_map [Fintype ι] (X : N.toPP.Sub β) (c : O) : (X.map (r c)).rows ι = (X.rows ι).map (mm r (diagonal fun _ => c)) := by
  have e : ∀ (x : ι × β → N.W) i, (fun k => act N.W (mm r (diagonal fun _ => c)) x (i, k)) = act N.W (r c) fun k => x (i, k) := fun x i => by
    ext k
    rw [act_apply, act_apply, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ n => by simp [mm, n.symm]) (by simp)]
    simp [mm]
  refine Sub.ext fun y => Sub.mem_rows.trans ⟨fun h => ?_, ?_⟩
  · choose z hz ez using h
    exact ⟨fun p => z p.1 p.2, Sub.mem_rows.2 hz, funext fun p => congrFun ((e (fun p => z p.1 p.2) p.1).trans (ez p.1)) p.2⟩
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨_, Sub.mem_rows.1 hx i, (e x i).symm⟩
omit [DecidableEq β] in
theorem rows_sup [Fintype ι] (X Y : N.toPP.Sub β) : (X ⊔ Y).rows ι = X.rows ι ⊔ Y.rows ι := by
  refine le_antisymm (fun y h => ?_) (sup_le (fun y h => Sub.mem_rows.2 fun i => Submodule.mem_sup_left (Sub.mem_rows.1 h i))
    fun y h => Sub.mem_rows.2 fun i => Submodule.mem_sup_right (Sub.mem_rows.1 h i))
  choose z hz w hw e using fun i => Submodule.mem_sup.1 (Sub.mem_rows.1 h i)
  exact Submodule.mem_sup.2 ⟨fun p => z p.1 p.2, Sub.mem_rows.2 hz, fun p => w p.1 p.2, Sub.mem_rows.2 hw, funext fun p => congrFun (e p.1) p.2⟩
omit [DecidableEq β] in
theorem rows_pow [Fintype ι] (U : N.toPP.Sub Unit) : (U.pow β).rows ι = U.pow (ι × β) := Sub.ext fun y => by
  simp only [Sub.mem_rows, Sub.mem_pow, Prod.forall]
namespace Qd
def Q : Type := D.A.1 ⧸ D.K.1.comap D.A.1.subtype
instance : AddCommGroup D.Q := inferInstanceAs (AddCommGroup (_ ⧸ _))
instance : Module R D.Q := inferInstanceAs (Module R (_ ⧸ _))
def mq (w : β → N.W) (h : w ∈ D.A.1) : D.Q := Submodule.Quotient.mk ⟨w, h⟩
def en : O →+* Module.End R D.Q where
  toFun a := Submodule.mapQ _ _ ((act N.W (r a)).restrict fun x h => D.sA a ⟨x, h, rfl⟩) fun x h => D.sK a ⟨x.1, h, rfl⟩
  map_one' := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun x => congrArg Submodule.Quotient.mk (Subtype.ext (by
    change act N.W (r 1) x.1 = x.1
    rw [map_one, act_one]))
  map_mul' a b := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun x => congrArg Submodule.Quotient.mk (Subtype.ext (by
    change act N.W (r (a * b)) x.1 = act N.W (r a) (act N.W (r b) x.1)
    rw [map_mul, act_mul_eq]; rfl))
  map_zero' := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun x => congrArg Submodule.Quotient.mk (Subtype.ext (by
    change act N.W (r 0) x.1 = 0
    ext; simp [act_apply]))
  map_add' a b := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun x => congrArg Submodule.Quotient.mk (Subtype.ext (by
    change act N.W (r (a + b)) x.1 = act N.W (r a) x.1 + act N.W (r b) x.1
    ext; simp [act_apply, add_smul, Finset.sum_add_distrib]))
theorem ker_le_ker_subquotientAction : RingHom.ker ρ ≤ RingHom.ker D.en := fun a h => LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun x =>
  (Submodule.Quotient.mk_eq_zero _).2 (D.ker a h ⟨x.1, x.2, rfl⟩)
instance : Module O' D.Q := Module.compHom D.Q (ρ.liftOfSurjective D.surj ⟨_, D.ker_le_ker_subquotientAction⟩)
def q (w : β → N.W) : D.Q := if h : w ∈ D.A.1 then D.mq w h else 0
variable {D}
theorem q_add {w w'} (h : w ∈ D.A.1) (h' : w' ∈ D.A.1) : D.q (w + w') = D.q w + D.q w' := by
  rw [q, q, q, dif_pos h, dif_pos h', dif_pos (add_mem h h')]; rfl
theorem q_zero {w} (h : w ∈ D.A.1) : D.q w = 0 ↔ w ∈ D.K.1 := by rw [q, dif_pos h]; exact Submodule.Quotient.mk_eq_zero _
theorem q_act (a) {w} (h : w ∈ D.A.1) : D.q (act N.W (r a) w) = ρ a • D.q w := by
  rw [q, q, dif_pos h, dif_pos (D.sA a ⟨w, h, rfl⟩)]
  change _ = ρ.liftOfSurjective D.surj ⟨_, D.ker_le_ker_subquotientAction⟩ (ρ a) _
  rw [ρ.liftOfSurjective_comp_apply]; rfl
theorem q_surj (y : D.Q) : ∃ w ∈ D.A.1, D.q w = y := Submodule.Quotient.induction_on _ y fun x => ⟨x.1, x.2, dif_pos x.2⟩
variable (D)
def RowsMemNumerator (x : ι × β → N.W) : Prop := ∀ i, (fun k => x (i, k)) ∈ D.A.1
def qq (x : ι × β → N.W) (i : ι) : D.Q := D.q fun k => x (i, k)
variable {D} {x y : ι × β → N.W}
theorem RowsMemNumerator.add (h : D.RowsMemNumerator x) (h' : D.RowsMemNumerator y) : D.RowsMemNumerator (x + y) ∧ D.qq (x + y) = D.qq x + D.qq y :=
  ⟨fun i => add_mem (h i) (h' i), funext fun i => q_add (h i) (h' i)⟩
theorem RowsMemNumerator.sub (h : D.RowsMemNumerator x) (h' : D.RowsMemNumerator y) : D.RowsMemNumerator (x - y) ∧ D.qq (x - y) = D.qq x - D.qq y :=
  have a : D.RowsMemNumerator (x - y) := fun i => sub_mem (h i) (h' i)
  ⟨a, eq_sub_of_add_eq (by rw [← (a.add h').2, sub_add_cancel])⟩
theorem subquotient_projection_surjective (z : ι → D.Q) : ∃ x, D.RowsMemNumerator x ∧ D.qq x = z := by
  choose w a e using fun i => q_surj (z i)
  exact ⟨fun p => w p.1 p.2, a, funext e⟩
theorem RowsMemNumerator.act [Fintype ι] (θ : Matrix κ ι O) (h : D.RowsMemNumerator x) :
    D.RowsMemNumerator (act N.W (mm r θ) x) ∧ D.qq (act N.W (mm r θ) x) = act D.Q (θ.map ρ) (D.qq x) := by
  have e : ∀ k, (fun c => AbcFoundations.act N.W (mm r θ) x (k, c)) = ∑ i, AbcFoundations.act N.W (r (θ k i)) fun c => x (i, c) := fun k => by
    ext c; simp only [act_apply, Finset.sum_apply, Fintype.sum_prod_type, mm]
  have s : ∀ (k) (s : Finset ι), (∑ i ∈ s, AbcFoundations.act N.W (r (θ k i)) fun c => x (i, c)) ∈ D.A.1 ∧
      D.q (∑ i ∈ s, AbcFoundations.act N.W (r (θ k i)) fun c => x (i, c)) = ∑ i ∈ s, ρ (θ k i) • D.qq x i := fun k s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨zero_mem _, (q_zero (zero_mem _)).2 (zero_mem _)⟩
    | insert i s n ih =>
      have := D.sA (θ k i) ⟨_, h i, rfl⟩
      rw [Finset.sum_insert n, Finset.sum_insert n, q_add this ih.1, ih.2, q_act _ (h i)]
      exact ⟨add_mem this ih.1, rfl⟩
  exact ⟨fun k => e k ▸ (s k _).1, funext fun k => (congrArg D.q (e k)).trans (s k _).2⟩
variable (D)
def lf (S : Submodule O' (ι → D.Q)) : Submodule R (ι × β → N.W) where
  carrier := {x | D.RowsMemNumerator x ∧ D.qq x ∈ S}
  add_mem' h h' := ⟨(h.1.add h'.1).1, (h.1.add h'.1).2 ▸ add_mem h.2 h'.2⟩
  zero_mem' := ⟨fun _ => zero_mem _, (show D.qq (0 : ι × β → N.W) = 0 from funext fun _ => (q_zero (zero_mem _)).2 (zero_mem _)) ▸ zero_mem _⟩
  smul_mem' c x h := ⟨fun i => D.A.1.smul_mem c (h.1 i), by
    obtain ⟨a, e⟩ := D.sc c
    rw [show D.qq (c • x) = ρ a • D.qq x from funext fun i => Eq.trans (congrArg D.q (by
      rw [e]; ext k; simp [act_apply, one_apply, ite_smul])) (q_act a (h.1 i))]
    exact S.smul_mem _ h.2⟩
variable {D} {S S' : Submodule O' (ι → D.Q)}
theorem subquotientLift_le_iff : D.lf S ≤ D.lf S' ↔ S ≤ S' := ⟨fun h z hz => by
  obtain ⟨x, a, rfl⟩ := subquotient_projection_surjective z; exact (h ⟨a, hz⟩).2, fun h _ a => ⟨a.1, h a.2⟩⟩
theorem subquotientLift_inf : D.lf (S ⊓ S') = D.lf S ⊓ D.lf S' := Submodule.ext fun _ => and_and_left
theorem subquotientLift_sup : D.lf (S ⊔ S') = D.lf S ⊔ D.lf S' := le_antisymm (fun x ⟨a, h⟩ => by
  obtain ⟨z, hz, z', hz', e⟩ := Submodule.mem_sup.1 h
  obtain ⟨y, c, rfl⟩ := subquotient_projection_surjective z
  refine Submodule.mem_sup.2 ⟨y, ⟨c, hz⟩, x - y, ⟨(a.sub c).1, ?_⟩, add_sub_cancel _ _⟩
  rwa [(a.sub c).2, ← e, add_sub_cancel_left]) (sup_le (subquotientLift_le_iff.2 le_sup_left) (subquotientLift_le_iff.2 le_sup_right))
variable [Fintype ι] [Fintype κ]
theorem subquotientLift_top : D.lf (⊤ : Submodule O' (ι → D.Q)) = (D.A.rows ι).1 := Submodule.ext fun _ => (and_iff_left trivial).trans Sub.mem_rows.symm
theorem subquotientLift_bot : D.lf (⊥ : Submodule O' (ι → D.Q)) = (D.K.rows ι).1 := Submodule.ext fun _ => Iff.trans
  ⟨fun h i => (q_zero (h.1 i)).1 (congrFun h.2 i), fun h => ⟨fun i => D.le (h i), funext fun i => (q_zero (D.le (h i))).2 (h i)⟩⟩ Sub.mem_rows.symm
theorem subquotientLift_map (θ : Matrix κ ι O) : D.lf (S.map (act D.Q (θ.map ρ))) = (D.lf S).map (act N.W (mm r θ)) ⊔ (D.K.rows κ).1 := by
  rw [← subquotientLift_bot]
  refine le_antisymm ?_ (sup_le ?_ (subquotientLift_le_iff.2 bot_le))
  · rintro y ⟨a, z, hz, e⟩
    obtain ⟨x, c, rfl⟩ := subquotient_projection_surjective z
    refine Submodule.mem_sup.2 ⟨_, ⟨x, ⟨c, hz⟩, rfl⟩, y - _, ⟨(a.sub (c.act θ).1).1, ?_⟩, add_sub_cancel _ _⟩
    rw [(a.sub (c.act θ).1).2, (c.act θ).2, e, sub_self]; exact zero_mem _
  · rintro _ ⟨x, ⟨a, h⟩, rfl⟩
    exact ⟨(a.act θ).1, _, h, (a.act θ).2.symm⟩
omit [Fintype κ] in
theorem subquotientLift_comap (θ : Matrix κ ι O) {S : Submodule O' (κ → D.Q)} :
    D.lf (S.comap (act D.Q (θ.map ρ))) = (D.A.rows ι).1 ⊓ (D.lf S).comap (act N.W (mm r θ)) := Submodule.ext fun x =>
  ⟨fun ⟨a, h⟩ => ⟨Sub.mem_rows.2 a, (a.act θ).1, (a.act θ).2 ▸ h⟩, fun ⟨a, _, h⟩ => ⟨Sub.mem_rows.1 a, by
    rwa [(RowsMemNumerator.act θ (Sub.mem_rows.1 a)).2] at h⟩⟩
theorem exists_subquotientLift_eq {X : N.toPP.Sub (ι × β)} (h : D.K.rows ι ≤ X) (h' : X ≤ D.A.rows ι) (s : ∀ a, X.map (mm r (diagonal fun _ => a)) ≤ X) :
    ∃ S, D.lf S = X.1 := by
  have i : ∀ {x}, x ∈ X.1 → D.RowsMemNumerator x := fun a => Sub.mem_rows.1 (h' a)
  refine ⟨⟨⟨⟨D.qq '' X.1, ?_⟩, 0, zero_mem _, (zero_mem (D.lf ⊥)).2⟩, ?_⟩, Submodule.ext fun x => ⟨?_, fun a => ⟨i a, x, a, rfl⟩⟩⟩
  · rintro _ _ ⟨x, a, rfl⟩ ⟨y, c, rfl⟩
    exact ⟨_, add_mem a c, ((i a).add (i c)).2⟩
  · rintro c _ ⟨x, a, rfl⟩
    obtain ⟨c, rfl⟩ := D.surj c
    refine ⟨_, s c ⟨x, a, rfl⟩, ((i a).act _).2.trans ?_⟩
    ext k; simp [act_apply, diagonal_apply, apply_ite ρ, ite_smul]
  · rintro ⟨a, y, hy, e⟩
    have : x - y ∈ X.1 := h (subquotientLift_bot.le ⟨(a.sub (i hy)).1, by rw [(a.sub (i hy)).2, e, sub_self]; exact zero_mem _⟩)
    simpa using add_mem this hy
omit [Fintype ι] [Fintype κ] in
theorem lm (D : Qd N r ρ) (t : Matrix κ ι O') : ∃ θ : Matrix κ ι O, θ.map ρ = t := by
  choose f hf using fun a c => D.surj (t a c)
  exact ⟨.of f, Matrix.ext hf⟩
omit [Fintype ι] in
theorem mem_of [f : Fintype ι] {X : N.toPP.Sub (ι × β)} (m : X ∈ N.L _) (e : D.lf S = X.1) :
    ∃ h : D.lf S ∈ N.D (ι × β), ∀ [Fintype ι], (⟨_, h⟩ : N.toPP.Sub _) ∈ N.L (ι × β) := by
  obtain ⟨X, hX⟩ := X
  obtain rfl : D.lf S = X := e
  exact ⟨hX, @fun f' => by obtain rfl := Subsingleton.elim f f'; exact m⟩
variable (D)
def pp : PP.{0} O' where
  W := D.Q
  D ι := {S | ∃ h : D.lf S ∈ N.D (ι × β), ∀ [Fintype ι], (⟨_, h⟩ : N.toPP.Sub _) ∈ N.L (ι × β)}
  bot_mem ι _ := mem_of (D.mK ι) subquotientLift_bot
  inf_mem := fun ⟨_, l⟩ ⟨_, l'⟩ => mem_of ((N.L _).inf_mem l l') subquotientLift_inf
  sup_mem := fun ⟨_, l⟩ ⟨_, l'⟩ => mem_of ((N.L _).sup_mem l l') subquotientLift_sup
  map_mem := fun t _ ⟨_, l⟩ => by
    obtain ⟨θ, rfl⟩ := D.lm t
    exact mem_of (N.map_sup_mem (mm r θ) _ l _ (D.mK _)) (subquotientLift_map θ)
  comap_mem := fun t _ ⟨_, l⟩ => by
    obtain ⟨θ, rfl⟩ := D.lm t
    exact mem_of (N.inf_comap_mem (mm r θ) _ (D.mA _) _ l) (subquotientLift_comap θ)
variable {D}
def lam (S : D.pp.Sub ι) : N.toPP.Sub (ι × β) := ⟨_, S.2.1⟩
variable {S S' : D.pp.Sub ι}
theorem lam_mem (S : D.pp.Sub ι) : lam S ∈ N.L _ := S.2.2
theorem lam_le : lam S ≤ lam S' ↔ S ≤ S' := subquotientLift_le_iff
theorem lam_inj (h : lam S = lam S') : S = S' := le_antisymm (lam_le.1 h.le) (lam_le.1 h.ge)
theorem lam_inf : lam (S ⊓ S') = lam S ⊓ lam S' := Subtype.ext subquotientLift_inf
theorem lam_sup : lam (S ⊔ S') = lam S ⊔ lam S' := Subtype.ext subquotientLift_sup
theorem lam_top : lam (⊤ : D.pp.Sub ι) = D.A.rows ι := Subtype.ext subquotientLift_top
theorem lam_bot : lam (⊥ : D.pp.Sub ι) = D.K.rows ι := Subtype.ext subquotientLift_bot
theorem lam_map (θ : Matrix κ ι O) : lam (S.map (θ.map ρ)) = (lam S).map (mm r θ) ⊔ D.K.rows κ := Subtype.ext (subquotientLift_map θ)
theorem lam_comap (θ : Matrix κ ι O) {S : D.pp.Sub κ} : lam (S.comap (θ.map ρ)) = D.A.rows ι ⊓ (lam S).comap (mm r θ) :=
  Subtype.ext (subquotientLift_comap θ)
theorem lam_lo : D.K.rows ι ≤ lam S := lam_bot.ge.trans (lam_le.2 bot_le)
theorem lam_hi : lam S ≤ D.A.rows ι := (lam_le.2 le_top).trans lam_top.le
theorem lam_st (a) : (lam S).map (mm r (diagonal fun _ => a)) ≤ lam S := le_sup_left.trans ((lam_map _).ge.trans (lam_le.2 (by
  rw [diagonal_map (map_zero _), ← smul_one_eq_diagonal]; exact (Sub.map_smul_le _ _ _).trans (Sub.map_one _).le)))
theorem ex_lam {X : N.toPP.Sub (ι × β)} (m : X ∈ N.L _) (h : D.K.rows ι ≤ X) (h' : X ≤ D.A.rows ι)
    (s : ∀ a, X.map (mm r (diagonal fun _ => a)) ≤ X) : ∃ S : D.pp.Sub ι, lam S = X :=
  let ⟨S, e⟩ := exists_subquotientLift_eq h h' s
  ⟨⟨S, mem_of m e⟩, Subtype.ext e⟩
variable (D)
theorem pre : IsPreLen D.pp fun S S' => N.rel (lam S) (lam S') where
  rel_of_le h := N.rel_of_le (lam_le.2 h)
  rel_inf _ _ := by rw [lam_inf, N.rel_inf]
  rel_add h h' := N.rel_add (lam_le.2 h) (lam_le.2 h')
  rel_map t S S' := by
    obtain ⟨θ, rfl⟩ := D.lm t
    rw [lam_sup, lam_map, sup_assoc, sup_eq_right.2 lam_lo, N.rel_map, lam_comap, ← N.rel_inf _ (_ ⊓ _), ← inf_assoc, inf_eq_left.2 lam_hi, N.rel_inf]
def fl : FiniteLengthSystem.{0} O' := FiniteLengthSystem.of (PreLen.of _ _ D.pre)
  { strict := fun e => lam_le.1 (N.strict e)
    complete := PreLen.complete_of_lim fun ι _ S h => by
      obtain ⟨X, t⟩ := N.complete.exists_lim (fun n => lam (S n)) h
      have k : ∀ {Y Z : N.toPP.Sub (ι × β)}, (∀ n, N.rel Y Z ≤ N.rel (lam (S n)) X + N.rel X (lam (S n))) → Y ≤ Z := fun l =>
        N.strict (le_zero_iff.1 (ge_of_tendsto' t l))
      obtain ⟨Y, rfl⟩ := ex_lam (D := D) (N.closed _ X (fun n => lam_mem (S n)) t) (k fun n => (N.rel_mono_left lam_lo _).trans le_self_add)
        (k fun n => (N.rel_anti_right _ lam_hi).trans le_add_self) fun a => k fun n => (N.rel_triangle _ (lam (S n)) _).trans (by
          rw [add_comm]; exact add_le_add le_rfl ((N.rel_anti_right _ (lam_st a)).trans (N.rel_map_le _ _ _)))
      exact ⟨Y, t⟩
    fin := NormSys.rel_ne_top ⟨_, lam_mem ⊤⟩ ⟨_, lam_mem ⊥⟩ }
theorem subquotient_length_eq_relative (S : D.fl.Sub ι) : lg S = (N.rel (lam S) (D.K.rows ι)).toReal := by rw [← lam_bot]; rfl
end Qd
end Ww

end JetModuleSystems
