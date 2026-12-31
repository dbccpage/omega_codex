import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.DeepIwahoriSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_b1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.LocalWhittakerTest GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂)
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

structure Lo (v : Pl k) (J : Subgroup (GL (Fin m) (v.adicCompletion k))) (χ : GL (Fin m) (v.adicCompletion k) → ℂ) : Prop where
  mul : ∀ x ∈ J, ∀ y ∈ J, χ (x * y) = χ x * χ y
  one : χ 1 = 1
  nh : {x | x ∈ J ∧ χ x = 1} ∈ 𝓝 1
  uni : ∀ y ∈ J, Uni y → χ y = psi (ev v (sup 0 y))

theorem sup_int (B : ConverseTheoremPreliminaries.St_base) {v : Pl k} {x : GL (Fin m) (v.adicCompletion k)} (hx : x ∈ KO v m) : ‖sup 0 x‖ ≤ 1 := by
  refine norm_sum_le_adicCompletion₂ (B.bas k) v _ _ zero_le_one fun a _ => norm_sum_le_adicCompletion₂ (B.bas k) v _ _ zero_le_one fun b _ => ?_
  split_ifs
  · exact (((B.cmp k m).ko v x).1 hx a b).1
  · simp
theorem psi_int (B : ConverseTheoremPreliminaries.St_base) {x : Ad k} (h : IsIntegralAdele₂ x) (h0 : pinf x = 0) : psi x = 1 := by
  rw [(B.psi k).2.2.2.2 x h, h0, ee]; simp
theorem psi_ev (B : ConverseTheoremPreliminaries.St_base) {v : Pl k} {x : v.adicCompletion k} (h : ‖x‖ ≤ 1) : psi (ev v x) = 1 := by
  refine psi_int B (fun w => ?_) ((B.bas k).ev v x).1
  by_cases e : w = v
  · subst e; rwa [((B.bas k).ev _ x).2.1]
  · rw [((B.bas k).ev v x).2.2 w e]; simp
theorem maximalCompact_nh (B : ConverseTheoremPreliminaries.St_base) (v : Pl k) : (KO v m : Set (GL (Fin m) (v.adicCompletion k))) ∈ 𝓝 1 := by
  have h : finitePlaceEmbedding v ⁻¹' (BoundedEntriesSet₂ 2 : Set (G k m)) ∈ 𝓝 1 := (jFin_cont B v).continuousAt.preimage_mem_nhds (by rw [map_one]; exact (B.om k m).nhd)
  filter_upwards [h] with x hx
  have := (B.om k m).ko _ _ hx v
  rwa [((B.cmp k m).jF v x).2.1] at this
theorem openSubgroup_integral_aux (B : ConverseTheoremPreliminaries.St_base) (v : Pl k) : Lo v (KO v m) fun _ => 1 :=
  ⟨fun _ _ _ _ => (mul_one _).symm, rfl, by filter_upwards [maximalCompact_nh B v] with x hx using ⟨hx, rfl⟩, fun y hy _ => (psi_ev B (sup_int B hy)).symm⟩
theorem openSubgroup_character_aux (B : ConverseTheoremPreliminaries.St_base) {v : Pl k} {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (h : IwahoriForms.IsUnitaryCharactersOfLevel v t ξ) :
    Lo v (DeepIwahoriSubgroup (B.bas k) (B.cmp k m) v t h.2.1) fun x => ((∏ a : Fin m, ξ a (GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives.dd x a) : ℂˣ) : ℂ) := by
  have key : ∀ x ∈ DeepIwahoriSubgroup (B.bas k) (B.cmp k m) v t h.2.1, (∀ a, ‖(x.val - 1) a a‖ ≤ ‖t‖) → ((∏ a : Fin m, ξ a (GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives.dd x a) : ℂˣ) : ℂ) = 1 := fun x hx h1 => by
    rw [Finset.prod_eq_one fun (a : Fin m) _ => h.2.2.1 a _ ?_, Units.val_one]
    rw [diagonalEntryUnit_val (B.bas k) (B.cmp k m) (mem_IwS_of_mem_ItS h.2.1 hx)]
    simpa using h1 a
  refine ⟨fun x hx y hy => ?_, key 1 (one_mem _) fun a => by simp, ?_, fun y hy hu => ?_⟩
  · rw [← Units.val_mul]
    exact congrArg Units.val ((GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives.chi (B.bas k) (B.cmp k m) h).map_mul ⟨x, hx⟩ ⟨y, hy⟩)
  · have h2 : ∀ᶠ x : GL (Fin m) (v.adicCompletion k) in 𝓝 1, ∀ a b, ‖(x.val - 1) a b‖ < ‖t‖ := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      have c : Continuous fun x : GL (Fin m) (v.adicCompletion k) => ‖(x.val - 1) a b‖ := ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
      exact c.continuousAt.eventually_lt continuousAt_const (by simpa using h.1)
    filter_upwards [h2, maximalCompact_nh B v] with x h2 hx
    have : x ∈ DeepIwahoriSubgroup (B.bas k) (B.cmp k m) v t h.2.1 := ⟨hx, fun a b hab => by simpa [Matrix.one_apply_ne hab.ne'] using (h2 a b).le⟩
    exact ⟨this, key x this fun a => (h2 a a).le⟩
  · rw [psi_ev B (sup_int B hy.1)]
    exact key y hy fun a => by simp [hu a a le_rfl]

theorem uni_ext (B : ConverseTheoremPreliminaries.St_base) {g : G k m} (h1 : Uni (glInfiniteComponent g)) (h2 : ∀ v, Uni (gv v g)) : Uni g := by
  intro a b hab
  refine (B.bas k).ext _ _ ((h1 a b hab).trans ?_) fun v => (h2 v a b hab).trans ?_ <;> split_ifs <;> simp
theorem Uni_jE_and_sup_jE_eq_einf (B : ConverseTheoremPreliminaries.St_base) {y : GL (Fin m) (EE k)} (h : Uni y) : Uni (jE y : G k m) ∧ sup 0 (jE y : G k m) = infiniteInclusion (sup 0 y) := by
  have C := (B.cmp k m).jE y
  refine ⟨uni_ext B (by rwa [C.1]) fun v => by rw [C.2]; exact (UpperUnipotentSubgroup₂ (B.mat _ m)).one_mem, (B.bas k).ext _ _ ?_ fun v => ?_⟩
  · rw [← sup_map (B.mat _ m), ((B.bas k).infiniteEmbeddingComponents _).1]; exact congrArg _ C.1
  · rw [← sup_map (B.mat _ m), ((B.bas k).infiniteEmbeddingComponents _).2]; exact (congrArg _ (C.2 v)).trans (sup_one (B.mat _ m))
theorem om1 (B : ConverseTheoremPreliminaries.St_base) {x : G k m} (h : glInfiniteComponent x = 1) (h2 : ∀ v, gv v x ∈ KO v m) : x ∈ BoundedEntriesSet₂ ‖(1 : EE k)‖ := by
  have : ∀ x : G k m, glInfiniteComponent x = 1 → (∀ v, gv v x ∈ KO v m) → ∀ a b, x.val a b ∈ box ‖(1 : EE k)‖ := fun x h h2 a b => by
    refine ⟨?_, fun v => (((B.cmp k m).ko v _).1 (h2 v) a b).1⟩
    rw [show pinf (x.val a b) = (1 : Matrix (Fin m) (Fin m) (EE k)) a b from congrArg (fun g : GL (Fin m) (EE k) => g.val a b) h, one_apply]
    split_ifs <;> simp
  exact fun a b => ⟨this x h h2 a b, this x⁻¹ (by rw [map_inv, h, inv_one]) (fun v => by rw [map_inv]; exact inv_mem (h2 v)) a b⟩

variable {u₀ u₁ : Pl k} (J₀ : Subgroup (GL (Fin m) (u₀.adicCompletion k))) (J₁ : Subgroup (GL (Fin m) (u₁.adicCompletion k)))
def OpenLevelSubgroup : Subgroup (G k m) := J₀.comap (gv u₀) ⊓ (J₁.comap (gv u₁) ⊓ ⨅ v, ⨅ _ : v ≠ u₀, (KO v m).comap (gv v))
theorem mem_openLevelSubgroup_iff (x : G k m) : x ∈ OpenLevelSubgroup J₀ J₁ ↔ gv u₀ x ∈ J₀ ∧ gv u₁ x ∈ J₁ ∧ ∀ v ≠ u₀, gv v x ∈ KO v m := by
  simp [OpenLevelSubgroup, Subgroup.mem_iInf]
def ψf (y : G k m) : ℂ := psi (sup 0 y - infiniteInclusion (pinf (sup 0 y)))
variable {J₀ J₁}
theorem cpG (B : ConverseTheoremPreliminaries.St_base) (hne : u₀ ≠ u₁) {χ₀ χ₁} (h0 : Lo u₀ J₀ χ₀) (h1 : Lo u₁ J₁ χ₁) :
    CompatibleCharacterPair (UpperUnipotentSubgroup₂ (B.mat (Ad k) m)) (OpenLevelSubgroup J₀ J₁) ψf fun x => χ₀ (gv u₀ x) * χ₁ (gv u₁ x) := by
  have b := B.bas k
  refine ⟨fun y hy y' hy' => ?_, fun y hy y' hy' => ?_, fun z hz hz' => ?_⟩
  · rw [ψf, ψf, ψf, (B.mat _ m).sup 0 y y' hy hy', ← (B.psi k).1, map_add, map_add]; congr 1; ring
  · rw [mem_openLevelSubgroup_iff] at hy hy'
    rw [map_mul, map_mul, h0.mul _ hy.1 _ hy'.1, h1.mul _ hy.2.1 _ hy'.2.1]; ring
  · rw [mem_openLevelSubgroup_iff] at hz'
    have u : ∀ v, Uni (gv v z) := fun v => uni_map (B.mat _ m) (B.mat _ m) _ hz
    rw [h0.uni _ hz'.1 (u _), h1.uni _ hz'.2.1 (u _), psi_ev B (sup_int B (hz'.2.2 _ hne.symm)), mul_one, ψf,
      ← add_sub_cancel (ev u₀ (sup 0 (gv u₀ z))) (sup 0 z - _), (B.psi k).1, psi_int B (x := _ - _), mul_one]
    · intro v
      rw [map_sub, map_sub, (b.infiniteEmbeddingComponents _).2, sub_zero, ← sup_map (B.mat _ m)]
      by_cases e : v = u₀
      · subst e; rw [(b.ev _ _).2.1]; exact (congrArg norm (sub_self _)).trans_le (by simp)
      · rw [(b.ev _ _).2.2 v e, sub_zero]; exact sup_int B (hz'.2.2 v e)
    · rw [map_sub, map_sub, (b.infiniteEmbeddingComponents _).1, (b.ev _ _).1, sub_self, sub_zero]
theorem nhG (B : ConverseTheoremPreliminaries.St_base) {χ₀ χ₁} (h0 : Lo u₀ J₀ χ₀) (h1 : Lo u₁ J₁ χ₁) : ∀ᶠ x in 𝓝 (1 : G k m), x ∈ OpenLevelSubgroup J₀ J₁ ∧ χ₀ (gv u₀ x) * χ₁ (gv u₁ x) = 1 := by
  have c := (B.cmp k m).cont.2.2
  filter_upwards [(c u₀).continuousAt.preimage_mem_nhds (by rw [map_one]; exact h0.nh), (c u₁).continuousAt.preimage_mem_nhds (by rw [map_one]; exact h1.nh), (B.om k m).nhd] with x a b e
  exact ⟨(mem_openLevelSubgroup_iff _ _ _).2 ⟨a.1, b.1, fun v _ => (B.om k m).ko _ _ e v⟩, by rw [a.2, b.2, mul_one]⟩
theorem exists_isCompact_of_components_mem (B : ConverseTheoremPreliminaries.St_base) (h : IsCompact (J₀ : Set (GL (Fin m) (u₀.adicCompletion k)))) {Ω : Set (GL (Fin m) (EE k))} (hΩ : IsCompact Ω) :
    ∃ C : Set (G k m), IsCompact C ∧ ∀ x, glInfiniteComponent x ∈ Ω → gv u₀ x ∈ J₀ → (∀ v ≠ u₀, gv v x ∈ KO v m) → x ∈ C := by
  have c := B.cmp k m
  refine ⟨finitePlaceEmbedding u₀ '' (J₀ : Set (GL (Fin m) (u₀.adicCompletion k))) * (jE '' Ω * BoundedEntriesSet₂ ‖(1 : EE k)‖), (h.image (jFin_cont B _)).mul ((hΩ.image c.cont.2.1).mul ((B.om k m).cpt _)), fun x h1 h2 h3 =>
    ⟨_, ⟨_, h2, rfl⟩, _, ⟨_, ⟨_, h1, rfl⟩, (jE (glInfiniteComponent x))⁻¹ * (finitePlaceEmbedding u₀ (gv u₀ x))⁻¹ * x, om1 B ?_ fun v => ?_, rfl⟩, by simp [mul_assoc]⟩⟩
  · simp [(c.jE _).1, (c.jF _ _).1]
  · by_cases e : v = u₀
    · subst e; simp [(c.jE _).2, (c.jF _ _).2.1]
    · simpa [(c.jE _).2, (c.jF _ _).2.2 v e] using h3 v e

end GeneralLinearForms.Proofs₂.PoincareParseval_b1
