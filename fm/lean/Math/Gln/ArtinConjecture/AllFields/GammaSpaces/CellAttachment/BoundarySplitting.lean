import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.ExtIsomorphisms
import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.Truncation
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

variable {Γ κ : Type} [Group Γ] [Field κ] {Y T : SimplicialGSet (Γ × κˣ)} {m : ℕ}
local notation "χ" => Units.coeHom κ

def EquivariantTwistedChains : SimplicialGSet (Γ × κˣ) ⥤ SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} κ) ℕ := toK ⋙ twistedChainsDiagram χ _

abbrev TwistedChainTerm (T : SimplicialGSet (Γ × κˣ)) (i : ℕ) : SingleObj Γ ⥤ ModuleCat.{0} κ where
  obj _ := ((C χ).obj T).X i
  map g := (twistedChainAction χ T g).f i
  map_id := (((pack κ _ _).obj (EquivariantTwistedChains.obj T)).X i).map_id
  map_comp := (((pack κ _ _).obj (EquivariantTwistedChains.obj T)).X i).map_comp

abbrev chainTermMap (u : Y ⟶ T) (i : ℕ) : TwistedChainTerm Y i ⟶ TwistedChainTerm T i := ⟨fun _ => ((C χ).map u).f i, (((pack κ _ _).map (EquivariantTwistedChains.map u)).f i).naturality⟩

abbrev ar (g : Γ) : SingleObj.star Γ ⟶ SingleObj.star Γ := g

@[reducible] def repAction (M : SingleObj Γ ⥤ ModuleCat.{0} κ) : MulAction (Γ × κˣ) (M.obj (.star Γ)) where
  smul g x := χ g.2 • M.map (ar g.1) x
  one_smul x := show χ 1 • M.map (𝟙 _) x = x by simp
  mul_smul g h x := show χ (g.2 * h.2) • M.map (ar h.1 ≫ ar g.1) x = χ g.2 • M.map (ar g.1) (χ h.2 • M.map (ar h.1) x) by
    simp only [map_mul, mul_smul, M.map_comp, map_smul, ModuleCat.comp_apply]

variable [Nontriv (Units.coeHom κ)] {u : Y ⟶ T}

lemma RelFree.lift (hu : RelFree u) {M N : SingleObj Γ ⥤ ModuleCat.{0} κ} (π : M ⟶ N) [Epi π] (a : TwistedChainTerm T m ⟶ N) (ha : chainTermMap u m ≫ a = 0) :
    ∃ b : TwistedChainTerm T m ⟶ M, chainTermMap u m ≫ b = 0 ∧ b ≫ π = a := by
  classical
  let _ := repAction M
  have sm (g : Γ × κˣ) (y : M.obj (.star Γ)) : g • y = χ g.2 • M.map (ar g.1) y := rfl
  have a₀ (y) : a.app (.star Γ) (gen χ T (u.f y)) = 0 := by simpa using congrArg (fun f => f.app (.star Γ) (gen χ Y y)) ha
  have a₁ (g : Γ × κˣ) (x) : a.app (.star Γ) (gen χ T (g • x)) = χ g.2 • N.map (ar g.1) (a.app (.star Γ) (gen χ T x)) := by
    rw [show gen χ T (g • x) = χ g.2 • (twistedChainAction χ T g.1).f _ (gen χ T x) by rw [cact_gen_eq_gen_smul, ← gen_smul, smul_smul]; simp, map_smul]
    exact congrArg _ (NatTrans.naturality_apply a (ar g.1) _)
  let S := freePart (Γ × κˣ) (T.S ⦋m⦌)
  obtain ⟨f, hf, H⟩ := equivariant_choice (G := Γ × κˣ) (S := S) (fun g x h => x.2 g (congrArg Subtype.val h))
    (fun x (y : M.obj (.star Γ)) => π.app _ y = a.app (.star Γ) (gen χ T x.1) ∧ ∀ z, u.f z = x.1 → y = 0)
    (fun g x y h => ⟨by rw [sm, map_smul, NatTrans.naturality_apply, h.1, SubMulAction.val_smul, a₁],
      fun z hz => by rw [sm, h.2 (g⁻¹ • z) (by simp [hz]), map_zero, smul_zero]⟩) fun x => by
      by_cases! h : ∃ z, u.f z = x.1
      · obtain ⟨z, h⟩ := h; exact ⟨0, by rw [← h, a₀, map_zero], fun _ _ => rfl⟩
      · exact ((ModuleCat.epi_iff_surjective (π.app (.star Γ))).1 inferInstance _).imp fun y e => ⟨e, fun z e => absurd e (h z)⟩
  let F (x) := if h : x ∈ S then f ⟨x, h⟩ else 0
  have hF (g : Γ × κˣ) (x) : F (g • x) = χ g.2 • M.map (ar g.1) (F x) := by
    by_cases h : x ∈ S <;> simp only [F, S.smul_mem_iff' g, h, dite_true, dite_false, map_zero, smul_zero]
    exact hf g ⟨x, h⟩
  obtain ⟨b, hb⟩ := exists_lift χ T F fun a x => (hF _ x).trans (congrArg _ (M.map_id_apply _ _))
  obtain ⟨b, rfl⟩ := ModuleCat.hom_surjective b
  have h₁ (g : Γ) : (twistedChainAction χ T g).f m ≫ b = b ≫ M.map (ar g) := ModuleCat.hom_ext (lin_ext (by simp [hb, hF]))
  have h₂ : ((C χ).map u).f m ≫ b = 0 := ModuleCat.hom_ext (lin_ext fun y => by simpa [hb, F] using fun h => (H ⟨_, h⟩).2 y rfl)
  have h₃ : b ≫ π.app _ = a.app (.star Γ) := ModuleCat.hom_ext (lin_ext fun x => by
    by_cases h : x ∈ S
    · simpa [hb, F, h] using (H ⟨x, h⟩).1
    obtain e | ⟨y, rfl⟩ := hu.of_not_free h
    exacts [by simp [e], by simp [hb, F, h, a₀]])
  exact ⟨⟨fun _ => b, fun _ _ => h₁⟩, NatTrans.ext (funext fun _ => h₂), NatTrans.ext (funext fun _ => h₃)⟩

theorem RelFree.split (hu : RelFree u) (hY : Dim Y m) (h : ∀ j : ℤ, -m - 2 ≤ j → j ≤ -m → IsComplexIsoAtDegree true (EquivariantTwistedChains.map u) j) : Split T m := by
  have h₁ (i) : Mono (chainTermMap u i) :=
    (NatTrans.mono_iff_mono_app _).2 fun _ => (ModuleCat.mono_iff_injective _).2 (map_injective χ u (hu.inj _))
  have h₂ (i) : Projective (cokernel (chainTermMap u i)) := ⟨fun a π _ => by
    obtain ⟨b, h, e⟩ := hu.lift π (cokernel.π _ ≫ a) (by rw [cokernel.condition_assoc, zero_comp])
    exact ⟨cokernel.desc _ b h, by rw [← cancel_epi (cokernel.π _), cokernel.π_desc_assoc, e]⟩⟩
  let d (i j : ℕ) : TwistedChainTerm T i ⟶ TwistedChainTerm T j := ⟨fun _ => ((C χ).obj T).d i j, fun _ _ g => (twistedChainAction χ T g).comm i j⟩
  let p : TwistedChainTerm T (m + 1) ⟶ TwistedChainTerm T (m + 1) := ⟨fun _ => (P χ T).f _, fun _ _ g => ModuleCat.hom_ext (LinearMap.ext (P_cact_comm χ (X := T) g))⟩
  obtain ⟨M, a, ι, _, _, e⟩ : ∃ (M : _) (a : _ ⟶ M) (ι : M ⟶ _), Epi a ∧ Mono ι ∧ a ≫ ι = d (m + 2) _ ≫ p :=
    ⟨_, _, _, by infer_instance, by infer_instance, Abelian.image.fac _⟩
  have h₃ : chainTermMap u _ ≫ a = 0 := by
    rw [← cancel_mono ι, Category.assoc, e, zero_comp]
    refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (lin_ext fun y => ?_))
    simp [d, p, ← d_map, P_low χ (((hY _ y).map u).mono m.le_succ), -Hom.comm_assoc]
  have h₄ : d (m + 3) _ ≫ a = 0 := by rw [← cancel_mono ι, Category.assoc, e, zero_comp]; ext : 2; simp [d]
  obtain ⟨b, hb⟩ : ∃ b, d (m + 2) (m + 1) ≫ b = a :=
    exists_cochain ((pack κ _ _).map (EquivariantTwistedChains.map u)) h₁ h₂ (n := m + 1) (fun j _ _ => h j (by omega) (by omega)) a h₃ h₄
  have e' (w) : ι.app _ (a.app (.star Γ) w) = (P χ T).f _ (((C χ).obj T).d (m + 2) (m + 1) w) := congrArg (fun f => f.app (.star Γ) w) e
  refine ⟨((b ≫ ι).app (.star Γ)).hom, fun g z => NatTrans.naturality_apply (b ≫ ι) (ar g) z, fun z => ?_, fun w => by rw [← e', ← hb]; rfl⟩
  exact ((ModuleCat.epi_iff_surjective (a.app (.star Γ))).1 inferInstance (b.app _ z)).imp fun w hw => by rw [← e', hw]; rfl

theorem trim (f : Y ⟶ T) (hY : Dim Y m) (h : ∀ j : ℤ, -m - 2 ≤ j → j ≤ -m → IsComplexIsoAtDegree true (EquivariantTwistedChains.map f) j) :
    ∃ (B T' : _) (r : T' ⟶ T) (u : unreducedSuspension Y ⟶ B) (b : B ⟶ unreducedSuspension T'), Dim B (m + 2) ∧ RelFree u ∧ (∀ j, IsComplexIsoAtDegree false (EquivariantTwistedChains.map r) j) ∧
      ∀ j : ℤ, -m - 2 ≤ j → IsComplexIsoAtDegree false (EquivariantTwistedChains.map b) j := by
  obtain ⟨T', u, r, rfl, hu, hr⟩ := exists_relFree f
  have hr (t j) : IsComplexIsoAtDegree t (EquivariantTwistedChains.map r) j := on_of_quasiIso fun _ => hr
  obtain ⟨B, v, b, h₁, h₂, h₃⟩ := hu.trim hY (hu.split hY fun j a b => (hr _ j).right.1 (by rw [← Functor.map_comp]; exact h j a b))
  exact ⟨B, T', r, v, b, h₁, h₂, hr _, fun j _ => on_false.2 fun i _ _ =>
    (quasiIsoAt_iff_isIso_homologyMap ((C χ).map b) i).2 (h₃ i (by omega))⟩

end ArtinAllFields.GammaSpaceModel.Cell
