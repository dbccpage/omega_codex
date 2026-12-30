import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.PartialCut
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
namespace Gluing.PartialCut

variable {G Vertex Edge Leg Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q]
  {S : Set Edge} (Γ : PartialCut G Vertex Leg S) (e : Edge)

abbrev side (b : Bool) : Vertex := Γ.vertex (.inl (e, b))

def merged : Subgroup G :=
  (Subgroup.zpowers (Γ.path e) ⊔ ⨆ b, Γ.group (Γ.side e b)).topologicalClosure

theorem path_mem_merged : Γ.path e ∈ Γ.merged e :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))

theorem le_merged (b : Bool) : Γ.group (Γ.side e b) ≤ Γ.merged e := fun _ h =>
  Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem b h))

theorem isClosed_merged : IsClosed (Γ.merged e : Set G) := Subgroup.isClosed_topologicalClosure _

variable {e}

theorem merged_le {U : Subgroup G} (hU : IsClosed (U : Set G)) (ht : Γ.path e ∈ U)
    (h : ∀ b, Γ.group (Γ.side e b) ≤ U) : Γ.merged e ≤ U :=
  Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.2 ht) (iSup_le h)) hU

theorem eqOn_merged {ψ χ : G → Q} (hψ : IsHomOn (Γ.merged e) ψ) (hχ : IsHomOn (Γ.merged e) χ)
    (ht : ψ (Γ.path e) = χ (Γ.path e)) (h : ∀ b, ∀ x ∈ Γ.group (Γ.side e b), ψ x = χ x) :
    ∀ x ∈ Γ.merged e, ψ x = χ x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Γ.merged_le (U := (hψ.toHom.eqLocus hχ.toHom).map (Γ.merged e).subtype)
    ((Γ.isClosed_merged e).isClosedMap_subtype_val _
      ⟨hψ.locallyConstant.prodMk hχ.locallyConstant {p | p.1 ≠ p.2}⟩)
    ⟨⟨_, Γ.path_mem_merged e⟩, ht, rfl⟩ (fun b x hx => ⟨⟨x, Γ.le_merged e b hx⟩, h b x hx, rfl⟩) hx
  exact hy

omit [IsTopologicalGroup G] in
theorem loop_true (ht : Γ.path e = 1) : Γ.loop (.inl (e, true)) = (Γ.loop (.inl (e, false)))⁻¹ := by
  simpa [ht] using eq_inv_of_mul_eq_one_right (Γ.glue e)

private theorem exists_erase {α : Type} {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    ∃ l' : List α, l.Perm (a :: l') ∧ l'.Nodup ∧ ∀ f, f ∈ l' ↔ f ≠ a ∧ f ∈ l := by
  classical
  exact ⟨_, List.perm_cons_erase ha, hl.erase a, fun _ => hl.mem_erase_iff⟩

private theorem isFlag_diff (f : Edge × Bool ⊕ Leg) :
    IsFlag (S \ {e}) f ↔ f ≠ .inl (e, true) ∧ f ≠ .inl (e, false) ∧ IsFlag S f := by
  obtain ⟨_, _ | _⟩ | _ := f <;> simp [IsFlag, and_comm]

variable [Finite Vertex] (orders : LoopOrders)
include orders

theorem exists_merged [Finite Q] (he : e ∈ S) (φ : Vertex → G → Q) (s : Q)
    (hφ : ∀ v, IsHomOn (Γ.group v) (φ v))
    (hs : s * φ (Γ.side e false) (Γ.loop (.inl (e, false))) * s⁻¹ *
      φ (Γ.side e true) (Γ.loop (.inl (e, true))) = 1)
    (h : Γ.side e true = Γ.side e false ∨ Γ.path e = 1 ∧ s = 1) :
    ∃ ψ, IsHomOn (Γ.merged e) ψ ∧ (∀ b, ∀ x ∈ Γ.group (Γ.side e b), ψ x = φ (Γ.side e b) x) ∧
      ψ (Γ.path e) = s := by
  obtain ⟨P, _, _, R, hR, ord⟩ := Γ.exists_orderOf orders (Nat.card_pos (α := Q))
  obtain ⟨F, q, hF, hv, ht⟩ := Γ.exists_perm (N := Nat.card Q) (fun v x => (φ v x, R x)) {e}
    (fun _ => (s, R (Γ.path e))) (fun v _ => (hφ v).prod (isHomOn_hom hR))
    (fun f hf => by rw [Prod.orderOf, ord f hf, Nat.lcm_eq_right (orderOf_dvd_natCard _)])
    (by rintro e rfl; exact Prod.ext hs (by simpa using congrArg R (Γ.glue e)))
  replace ht := ht e he rfl
  have hq : ∀ b, q (Γ.side e b) = q (Γ.side e false) := by
    refine Bool.forall_bool.2 ⟨rfl, h.elim (congrArg q) fun h => mul_inv_eq_one.1 ?_⟩
    simpa only [h, map_one, Prod.mk_one_one, mul_one] using ht.symm
  let j := (MulAut.conj (q (Γ.side e false))).toMonoidHom.comp (MulAction.toPermHom (Q × P) (Q × P))
  obtain ⟨i, hi⟩ : Function.HasLeftInverse j :=
    ((MulAut.conj _).injective.comp MulAction.toPerm_injective).hasLeftInverse
  replace ht : j (s, R (Γ.path e)) = F (Γ.path e) := by rw [ht, hq true]; rfl
  replace hv (b x) (hx : x ∈ Γ.group (Γ.side e b)) : j (φ (Γ.side e b) x, R x) = F x := by
    rw [hv _ (Γ.vertex_mem _) x hx, hq b]; rfl
  have le : Γ.merged e ≤ j.range.comap F :=
    Γ.merged_le ⟨hF (Set.range j)ᶜ⟩ ⟨_, ht⟩ fun b x hx => ⟨_, hv b x hx⟩
  refine ⟨fun x => (i (F x)).1,
    ⟨(hF.comp_continuous continuous_subtype_val).comp fun y => (i y).1, fun hx hy => ?_⟩,
    fun b x hx => by simp only [← hv b x hx, hi _], by simp only [← ht, hi _]⟩
  obtain ⟨a, ha⟩ := le hx
  obtain ⟨b, hb⟩ := le hy
  rw [map_mul, ← ha, ← hb, ← map_mul, hi, hi, hi, Prod.fst_mul]

theorem isProfiniteHNNExtension_merged (he : e ∈ S) (h : Γ.side e true = Γ.side e false) :
    IsProfiniteHNNExtension (Γ.merged e) (Γ.group (Γ.side e false)) (Γ.path e) (Γ.loop (.inl (e, false)))
      (Γ.loop (.inl (e, true))) := by
  classical
  refine ⟨Γ.le_merged e _, Γ.path_mem_merged e, Γ.glue e, fun Q _ _ φ s hφ hs => ?_,
    fun Q _ ψ χ hψ hχ hv ht => Γ.eqOn_merged hψ hχ ht (Bool.forall_bool.2 ⟨hv, h ▸ hv⟩)⟩
  simpa [h] using Γ.exists_merged orders he (fun v => if v = Γ.side e false then φ else 1) s
    (fun v => by split_ifs with h; exacts [h ▸ hφ, isHomOn_one _]) (by simpa [h]) (.inl h)

theorem isAmalgam (he : e ∈ S) (h : Γ.side e true ≠ Γ.side e false) (ht : Γ.path e = 1) :
    IsAmalgam (Γ.merged e) (Γ.group (Γ.side e false)) (Γ.group (Γ.side e true))
      (Γ.loop (.inl (e, false))) := by
  classical
  refine ⟨Γ.le_merged e _, Γ.le_merged e _, fun Q _ _ φ₀ φ₁ h₀ h₁ hs => ?_, fun Q _ ψ χ hψ hχ h₀ h₁ =>
    Γ.eqOn_merged hψ hχ (by rw [ht, hψ.one, hχ.one]) (Bool.forall_bool.2 ⟨h₀, h₁⟩)⟩
  obtain ⟨ψ, hψ, hv, -⟩ := Γ.exists_merged orders he
    (fun v => if v = Γ.side e false then φ₀ else if v = Γ.side e true then φ₁ else 1) 1
    (fun v => by split_ifs with h h'; exacts [h ▸ h₀, h' ▸ h₁, isHomOn_one _])
    (by simpa [h, Γ.loop_true ht]) (.inr ⟨ht, rfl⟩)
  exact ⟨ψ, hψ, by simpa [h] using hv⟩

theorem piece_merged (he : e ∈ S) (h : Γ.side e true = Γ.side e false ∨ Γ.path e = 1) :
    ∃ (g : ℕ) (l : List _), l.Nodup ∧ (∀ f, f ∈ l ↔ IsFlag (S \ {e}) f ∧
      (Γ.vertex f = Γ.side e true ∨ Γ.vertex f = Γ.side e false)) ∧
      2 < 2 * g + l.length ∧ IsPiece (Γ.merged e) g (l.map Γ.loop) := by
  have first (b) : ∃ (g : ℕ) (l : List _), l.Nodup ∧
      (∀ f, f ∈ l ↔ f ≠ .inl (e, b) ∧ IsFlag S f ∧ Γ.vertex f = Γ.side e b) ∧
      2 < 2 * g + (l.length + 1) ∧
      IsPiece (Γ.group (Γ.side e b)) g (Γ.loop (.inl (e, b)) :: l.map Γ.loop) := by
    obtain ⟨g, l, hl, mem, hg, P⟩ := Γ.piece _ (Γ.vertex_mem (.inl (e, b)))
    obtain ⟨l', p, hl', mem'⟩ := exists_erase hl ((mem (.inl (e, b))).2 ⟨he, rfl⟩)
    exact ⟨g, l', hl', fun f => by rw [mem', mem], by rwa [p.length_eq] at hg, P.perm (p.map _)⟩
  obtain ⟨g₀, l₀, hl₀, mem₀, hg₀, P₀⟩ := first false
  by_cases hv : Γ.side e true = Γ.side e false
  · obtain ⟨l, p, hl, mem⟩ := exists_erase hl₀ ((mem₀ (.inl (e, true))).2 ⟨by simp, he, hv⟩)
    rw [p.length_eq, List.length_cons] at hg₀
    exact ⟨g₀ + 1, l, hl, fun f => by simp only [mem, mem₀, isFlag_diff, hv, or_self, and_assoc],
      by omega, (P₀.perm ((p.map _).cons _)).hnn (Γ.isProfiniteHNNExtension_merged orders he hv)⟩
  have ht := h.resolve_left hv
  obtain ⟨g₁, l₁, hl₁, mem₁, hg₁, P₁⟩ := first true
  refine ⟨g₀ + g₁, l₁ ++ l₀,
    hl₁.append hl₀ fun f h₁ h₀ => hv (((mem₁ f).1 h₁).2.2.symm.trans ((mem₀ f).1 h₀).2.2),
    fun f => ?_, by rw [List.length_append]; omega, ?_⟩
  · rw [List.mem_append, mem₀, mem₁, isFlag_diff]
    clear * - hv
    unfold side at *
    grind
  · rw [List.map_append]
    exact P₀.amalgam (Γ.loop_true ht ▸ P₁) (Γ.isAmalgam orders he hv ht)

theorem exists_contract (he : e ∈ S) (h : Γ.side e true = Γ.side e false ∨ Γ.path e = 1) :
    ∃ Γ' : PartialCut G Vertex Leg (S \ {e}), Γ'.loop = Γ.loop := by
  classical
  obtain ⟨π, π₁, π₂⟩ : ∃ π : Vertex → Vertex, (∀ b, π (Γ.side e b) = Γ.side e false) ∧
      ∀ v ≠ Γ.side e true, π v = v :=
    ⟨fun v => if v = Γ.side e true then Γ.side e false else v, by simp, fun v h => by simp [h]⟩
  obtain ⟨D, D₁, D₂⟩ : ∃ D : Vertex → Subgroup G, D (Γ.side e false) = Γ.merged e ∧
      ∀ v ≠ Γ.side e false, D v = Γ.group v :=
    ⟨Function.update Γ.group (Γ.side e false) (Γ.merged e), by simp, fun v h => by simp [h]⟩
  have split (v) : (∃ b, v = Γ.side e b) ∨ π v = v ∧ D v = Γ.group v :=
    or_iff_not_imp_left.2 fun h => ⟨π₂ v (h ⟨_, ·⟩), D₂ v (h ⟨_, ·⟩)⟩
  have le (v) : Γ.group v ≤ D (π v) := by
    obtain ⟨b, rfl⟩ | h := split v
    · simpa only [π₁, D₁] using Γ.le_merged e b
    · rw [h.1, h.2]
  have mem₀ : Γ.side e false ∈ {v ∈ Γ.V | π v = v} := ⟨Γ.vertex_mem _, π₁ _⟩
  have mem (v) (hv : v ∈ Γ.V) : π v ∈ {v ∈ Γ.V | π v = v} := by
    obtain ⟨b, rfl⟩ | h := split v
    · rwa [π₁]
    · exact h.1.symm ▸ ⟨hv, h.1⟩
  refine ⟨{
    V := {v ∈ Γ.V | π v = v}, nonempty := ⟨_, mem₀⟩, vertex := fun f => π (Γ.vertex f)
    vertex_mem := fun f => mem _ (Γ.vertex_mem f), group := D, loop := Γ.loop
    loop_mem := fun f => le _ (Γ.loop_mem f), path := Γ.path, glue := Γ.glue
    isClosed := ?closed, piece := ?piece, exists_hom := ?hom, unique := ?unique }, rfl⟩
  case closed =>
    intro v
    obtain rfl | hv := eq_or_ne v (Γ.side e false)
    exacts [D₁ ▸ Γ.isClosed_merged e, D₂ v hv ▸ Γ.isClosed v]
  case piece =>
    rintro v ⟨hV, hπ⟩
    have π₃ := π₁ true
    obtain rfl | hv := eq_or_ne v (Γ.side e false)
    · obtain ⟨g, l, hl, mem, P⟩ := Γ.piece_merged orders he h
      refine ⟨g, l, hl, fun f => (mem f).trans ?_, D₁ ▸ P⟩
      clear * - π₂ π₃
      grind
    · obtain ⟨g, l, hl, mem, P⟩ := Γ.piece v hV
      refine ⟨g, l, hl, fun f => ?_, D₂ v hv ▸ P⟩
      rw [mem, isFlag_diff]
      clear * - π₂ π₃ hv hπ
      unfold side at *
      grind
  case hom =>
    intro Q _ _ φ s hφ hs
    have h₀ : IsHomOn (Γ.merged e) (φ (Γ.side e false)) := D₁ ▸ hφ _ mem₀
    obtain ⟨F, q, hF, hv, ht⟩ := Γ.exists_hom Q (fun v => φ (π v))
      (Function.update s e (φ (Γ.side e false) (Γ.path e)))
      (fun v hv => (hφ _ (mem v hv)).mono (le v)) fun e' he' => by
        obtain rfl | ne := eq_or_ne e e'
        · have mt := Γ.path_mem_merged e
          have ml (b) := Γ.le_merged e b (Γ.loop_mem _)
          rw [Function.update_self, π₁, π₁, ← h₀.conj mt (ml _),
            ← h₀.mul (mul_mem (mul_mem mt (ml _)) (inv_mem mt)) (ml _), Γ.glue, h₀.one]
        · simpa only [Function.update_of_ne ne.symm] using hs e' ⟨he', ne.symm⟩
    have t₀ := ht e he
    rw [Function.update_self] at t₀
    have hq : ∀ b, q (Γ.side e b) = q (Γ.side e false) := Bool.forall_bool.2
      ⟨rfl, h.elim (congrArg q) fun h => mul_inv_eq_one.1 (by simpa [h, h₀.one] using t₀.symm)⟩
    have hπ (v) : q (π v) = q v := by
      obtain ⟨b, rfl⟩ | h := split v
      · rw [π₁, hq b]
      · rw [h.1]
    refine ⟨F, q, hF, fun v hV => ?_, fun e' he' => by
      rw [hπ, hπ, ht e' he'.1, Function.update_of_ne he'.2]⟩
    obtain rfl | ne := eq_or_ne v (Γ.side e false)
    · rw [D₁]
      exact Γ.eqOn_merged (isHomOn_hom hF) (h₀.map (MulAut.conj (q (Γ.side e false))).toMonoidHom)
        (by rw [t₀, hq true]) fun b x hx => by rw [hv _ (Γ.vertex_mem _) x hx, π₁, hq b]
    · simpa only [D₂ v ne, hV.2] using hv v hV.1
  case unique =>
    intro Q _ _ F F' q hF hF' hv ht
    obtain ⟨z, hz, h⟩ := Γ.unique Q F F' (fun v => q (π v)) hF hF'
      (fun v h x hx => hv _ (mem v h) x (le v hx)) fun e' he' => by
        obtain rfl | ne := eq_or_ne e e'
        · rw [π₁, π₁]
          exact hv _ mem₀ _ (D₁ ▸ Γ.path_mem_merged e)
        · exact ht e' ⟨he', ne.symm⟩
    exact ⟨z, fun v hv => by simpa only [hv.2] using hz v hv.1, h⟩

theorem exists_contract_isConj (he : e ∈ S) :
    ∃ Γ' : PartialCut G Vertex Leg (S \ {e}), ∀ f, IsConj (Γ.loop f) (Γ'.loop f) := by
  classical
  obtain ⟨Γ', h⟩ := (Γ.conj fun v => if v = Γ.side e false then Γ.path e else 1).exists_contract
    orders he <| or_iff_not_imp_left.2 fun (h : Γ.vertex _ ≠ Γ.vertex _) => by simp [conj, side, h]
  exact ⟨Γ', fun f => isConj_iff.2 ⟨_, (congrFun h f).symm⟩⟩

end Gluing.PartialCut

open Gluing in
theorem contraction_of (orders : LoopOrders) : Contraction := by
  intro G _ _ _ _ _ _ Γ S
  have key (T : Set Γ.Edge) :
      ∃ Γ' : PartialCut G Γ.Vertex Γ.Leg Tᶜ, ∀ f, IsConj (Γ.loop f) (Γ'.loop f) := by
    induction T, T.toFinite using Set.Finite.induction_on with
    | empty =>
      rw [Set.compl_empty]
      exact ⟨.ofCut Γ, fun _ => .refl _⟩
    | @insert e T he _ ih =>
      obtain ⟨Γ₁, h₁⟩ := ih
      obtain ⟨Γ₂, h₂⟩ := Γ₁.exists_contract_isConj orders he
      rw [show (insert e T)ᶜ = Tᶜ \ {e} by ext; simp [and_comm]]
      exact ⟨Γ₂, fun f => (h₁ f).trans (h₂ f)⟩
  obtain ⟨T, rfl⟩ := compl_surjective S
  obtain ⟨Γ', h⟩ := key T
  exact ⟨Γ'.toCut, .refl _, .refl _, fun _ => (h _).symm, fun _ => (h _).symm⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
