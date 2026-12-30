import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheory.RelativeGroups
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheory.RelativeChains
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.Tr.CellularHomologyTheory
open CategoryTheory Limits Simplicial SSet Function Finsupp

variable {p : ℕ} [Fact p.Prime] {h : HomologyTheory p} {X Y : SSet.{0}} {i : ℤ} {n : ℕ} {P R : Pair} (A : Y.Subcomplex)

theorem m_id' {a : Hom P P} (e : ∀ n, ∀ x ∈ P.B.obj n, a.f.app n x = x) (x : G h i P) : a.m x = x := by
  have : a.Q = 𝟙 _ := hext fun n o => match o with
    | none => rfl
    | .some x => cl_some.2 (e n _ x.2.1)
  exact Subtype.ext (show (h.H i).map a.Q x.1 = _ by rw [this, m1])

attribute [local irreducible] Hom.m Seq.d

abbrev disc (n : ℕ) : Pair := ⟨Δ[n], ⊤, Δ[n].skeleton n⟩
def cell (P : Pair) (a : P.Y.skeleton n ≤ P.A) (σ : P.Y _⦋n⦌) (b : σ ∈ P.B.obj _) : Hom (disc n) P :=
  ⟨SSet.yonedaEquiv.symm σ, fun _ _ _ => P.B.map _ b, sk_map _ a⟩
theorem cell_zero {a σ b} (m : σ ∈ P.A.obj (.op ⦋n⦌)) (x : G h i _) : (cell P a σ b).m x = 0 := 
  m_zero (a := cell P a σ b) (fun _ _ _ => P.A.map _ m) x
theorem m_cell (u : Hom P R) (a' : R.Y.skeleton n ≤ R.A) {a σ b} (x : G h i _) : u.m ((cell P a σ b).m x) = (cell R a' (u.f.app _ σ) (u.hB _ b)).m x :=
  (m_m ..).trans (m_congr (SSet.yonedaEquiv_symm_comp ..) x)

theorem cell_bij {a σ b} (m : σ ∉ P.A.obj (.op ⦋n⦌)) (c : P.B ≤ P.A ⊔ Subcomplex.ofSimplex σ) : Bijective ((cell P a σ b).m (h := h) (i := i)) := by
  refine Seq.excision (D := ⊤) ⟨le_top, ?_⟩ le_top
  rintro ⟨⟨k⟩⟩
  have ep {α : ⦋k⦌ ⟶ ⦋n⦌} (e : ULift.up α ∉ ((Δ[n] : SSet.{0}).skeleton n).obj (.op ⦋k⦌)) : Epi α := 
    epi_of (Y := Δ[n]) (x := ULift.up (𝟙 _)) (by rw [← Category.comp_id α] at e; exact e)
  refine ⟨?_, ?_, fun y e => ?_⟩
  · rintro ⟨α : ⦋k⦌ ⟶ ⦋n⦌⟩ e
    have := ep e.2
    refine ⟨⟨P.B.map _ b, fun e => m ?_⟩, trivial⟩
    rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.ofSimplex_map_of_epi α, Subcomplex.ofSimplex_le_iff]; exact e
  · rintro ⟨α : ⦋k⦌ ⟶ ⦋n⦌⟩ e ⟨β⟩ - e'
    have := ep e.2
    have nd : σ ∈ P.Y.nonDegenerate n := fun d => m (a _ (mem_sk.2 d))
    exact congrArg _ (P.Y.unique_nonDegenerate_map _ α ⟨σ, nd⟩ rfl β ⟨σ, nd⟩ e')
  · obtain ⟨α, rfl⟩ := (c _ e.1.1).resolve_left e.1.2
    exact ⟨⟨α.unop⟩, ⟨trivial, fun m => e.1.2 ((cell P a σ b).hA _ m)⟩, rfl⟩

theorem fil_le : fil A n ≤ fil A (n + 1) := sup_le_sup_left (Y.skeleton.monotone n.le_succ) A
theorem fil_succ_le {B : Y.Subcomplex} (l : fil A n ≤ B) (e : ∀ x : Y _⦋n⦌, x ∈ B.obj _) : fil A (n + 1) ≤ B := by
  rw [fil, skeleton_succ, ← sup_assoc]; exact sup_le l (iSup_le fun _ => (Subcomplex.ofSimplex_le_iff _ _).2 (e _))
abbrev lay (n : ℕ) : Pair := ⟨Y, fil A (n + 1), fil A n⟩
def cm (σ : Y _⦋n⦌) : G h i (disc n) →+ G h i (lay A n) := (cell (lay A n) le_sup_right σ (.inr (Y.mem_skeleton σ))).m
def Φ : (Y _⦋n⦌ →₀ G h i (disc n)) →+ G h i (lay A n) := liftAddHom (cm A)
theorem Φ_single (σ) (x : G h i (disc n)) : Φ A (single σ x) = cm A σ x := liftAddHom_apply_single ..

theorem Φ_surj (x : G h i (lay A n)) : ∃ c, Φ A c = x := by
  classical
  let U (s : Finset (Y _⦋n⦌)) := fil A n ⊔ s.sup Subcomplex.ofSimplex
  have mo : Monotone U := fun _ _ l => sup_le_sup_left (Finset.sup_mono l) _
  have le (s) : U s ≤ fil A (n + 1) := sup_le (fil_le A) (Finset.sup_le fun x _ => le_sup_of_le_right (Y.ofSimplex_le_skeleton x n.lt_succ_self))
  have mem {s σ} (m : σ ∈ s) : σ ∈ (U s).obj _ := .inr (Finset.le_sup (f := Subcomplex.ofSimplex) m _ (Subcomplex.mem_ofSimplex_obj σ))
  obtain ⟨s, y, rfl⟩ := G_union mo le (fil_succ_le A (le_iSup_of_le ∅ le_sup_left) fun x => le_iSup U {x} _ (mem (by simp))) x
  induction s using Finset.induction with
  | empty => exact ⟨0, by rw [G_zero (by simp [U]) y, map_zero, map_zero]⟩
  | insert σ s _ ih =>
    have t := triple (A := fil A n) le_sup_left (mo (s.subset_insert σ))
    have e : U (insert σ s) ≤ U s ⊔ Subcomplex.ofSimplex σ := by simp only [U, Finset.sup_insert]; order
    obtain ⟨a, ha⟩ : ∃ a, t.pr.m (y - (cell ⟨Y, U (insert σ s), fil A n⟩ le_sup_right σ (mem (by simp))).m a) = 0 := by
      by_cases m : σ ∈ (U s).obj _
      · exact ⟨0, G_zero (e.trans (sup_le le_rfl ((Subcomplex.ofSimplex_le_iff _ _).2 m))) _⟩
      simp only [map_sub, sub_eq_zero, m_cell t.pr (le_sup_of_le_left le_sup_right)]
      exact ((cell_bij (P := ⟨Y, U (insert σ s), U s⟩) m e).2 _).imp fun _ => Eq.symm
    obtain ⟨z, hz⟩ := t.ex₂ _ ha
    obtain ⟨c, hc⟩ := ih z
    refine ⟨c + single σ a, ?_⟩
    rw [← add_eq_of_eq_sub hz, map_add, map_add, hc, Φ_single, m_m, m_m]; rfl

theorem Φ_eq_zero {c : Y _⦋n⦌ →₀ G h i (disc n)} : Φ A c = 0 ↔ ∀ σ ∉ (fil A n).obj _, c σ = 0 := by
  rw [Φ, liftAddHom_apply]
  refine ⟨fun e σ m => ?_, fun e => Finset.sum_eq_zero fun σ m => cell_zero (P := lay A n) (not_imp_comm.1 (e σ) (mem_support_iff.1 m)) _⟩
  let D := fil A n ⊔ ⨆ τ : {τ // τ ≠ σ}, Subcomplex.ofSimplex τ.1
  have mem (τ) (e : τ ≠ σ) : τ ∈ D.obj _ := .inr (le_iSup (fun τ : {τ // τ ≠ σ} => Subcomplex.ofSimplex τ.1) ⟨τ, e⟩ _ (Subcomplex.mem_ofSimplex_obj τ))
  let u : Hom (lay A n) ⟨Y, fil A (n + 1), D⟩ := inc le_rfl le_sup_left
  replace e := congrArg u.m e
  simp only [map_finsuppSum, cm, m_cell u (le_sup_of_le_left le_sup_right), map_zero] at e
  rw [Finsupp.sum_eq_single σ] at e
  · refine (cell_bij (P := ⟨Y, fil A (n + 1), D⟩) (σ := σ) (fun k => ?_) (fil_succ_le A (le_sup_of_le_left le_sup_left) fun τ => ?_)).1 (e.trans (map_zero _).symm)
    · replace k := k.resolve_left m
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff] at k
      obtain ⟨τ, α, k⟩ := k
      have : Epi α := epi_of (Y := Y) (x := τ.1) fun e => m (.inr (k ▸ e))
      exact τ.2 (by simpa [SimplexCategory.eq_id_of_epi α] using k)
    · exact (ne_or_eq τ σ).imp (mem τ) (by rintro rfl; exact Subcomplex.mem_ofSimplex_obj τ)
  · exact fun τ _ k => cell_zero (P := ⟨Y, _, D⟩) (mem τ k) _
  · exact fun _ => map_zero _

def fan (n k : ℕ) : (Δ[n] : SSet.{0}).Subcomplex :=
  ⟨fun _ => {x | (∀ a, (x.down.toOrderHom a).1 = 0) ∨ ∃ j, k < j ∧ j ≤ n ∧ ∀ a, (x.down.toOrderHom a).1 ≠ j},
    fun _ _ m => m.imp (fun e _ => e _) fun ⟨j, a, b, e⟩ => ⟨j, a, b, fun _ => e _⟩⟩

theorem fan_zero {k} (l : k ≤ n) : ∀ i (x : G h i ⟨Δ[n], ⊤, fan n k⟩), x = 0 := by
  induction l using Nat.decreasingInduction with
  | self =>
    let v : (Δ[0] : SSet.{0}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.const _ _ 0)
    have : Mono v := mono_of fun _ _ _ _ => pt_eq _ _
    have e : fan n n = Subcomplex.range v := le_antisymm (by
      rintro m x (e | ⟨j, a, b, -⟩)
      · exact ⟨stdSimplex.const 0 0 m, ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => Fin.ext (e a).symm)))⟩
      · omega) (by rintro m _ ⟨x, rfl⟩; exact .inl fun _ => rfl)
    rw [e]
    refine fun _ => (seq_mono v le_top).zero fun i => (Bijective.of_comp_iff _ toG_bijective).1 ?_
    have := h.simplex i n (π _)
    have := h.simplex i 0 (v ≫ π _)
    have := IsIso.of_isIso_fac_right ((h.H i).map_comp v (π _)).symm
    convert toG_bijective.comp (ConcreteCategory.bijective_of_isIso ((h.H i).map v)) using 1
    exact funext fun x => (toG_map v x).symm
  | of_succ k l ih =>
    let B : (Δ[n] : SSet.{0}).Subcomplex := ⟨fun _ => {x | ∀ a, (x.down.toOrderHom a).1 ≠ k + 1}, fun _ _ e _ => e _⟩
    have s : Seq (inc (le_top (a := B)) (le_refl (fan n (k + 1)))) (fan n k) := seq_inc _ (fun _ _ m => m.imp id fun ⟨j, a, b⟩ => ⟨j, by omega, b⟩)
      (fun _ _ m => .inr ⟨k + 1, by omega, l, m⟩) (by
        rintro _ x (e | ⟨j, a, b, e⟩)
        · exact .inl (.inl e)
        obtain rfl | a := Nat.eq_or_lt_of_le a
        exacts [.inr e, .inl (.inr ⟨j, a, b, e⟩)])
    obtain ⟨ρ, fix, hρ⟩ : ∃ ρ : Fin (n + 1) →o Fin (n + 1), (∀ a, a.1 ≠ k + 1 → ρ a = a) ∧
        ∀ a, (ρ a).1 ≠ k + 1 ∧ (a.1 = 0 → (ρ a).1 = 0) ∧ ∀ j, k + 1 < j → a.1 ≠ j → (ρ a).1 ≠ j :=
      ⟨⟨fun a => ⟨if a.1 = k + 1 then k else a, by grind⟩, fun a b e => by simp only [Fin.le_def] at *; grind⟩, fun a e => Fin.ext (if_neg e), by simp only [OrderHom.coe_mk]; grind⟩
    let r : Hom ⟨Δ[n], ⊤, fan n (k + 1)⟩ ⟨Δ[n], B, fan n (k + 1)⟩ := ⟨SSet.stdSimplex.map (SimplexCategory.mkHom ρ), fun _ _ _ _ => (hρ _).1,
      fun _ _ m => m.imp (fun e a => (hρ _).2.1 (e a)) fun ⟨j, u, v, e⟩ => ⟨j, u, v, fun a => (hρ _).2.2 j u (e a)⟩⟩
    intro i x
    refine s.zero (fun i => ⟨LeftInverse.injective (g := r.m) fun y => (m_m ..).trans (m_id' (fun _ x m => ?_) y), fun y => ⟨0, by rw [map_zero, ih i y]⟩⟩) x
    exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => fix _ (m a))))

theorem horn_zero : ∀ i (x : G h i ⟨Δ[n + 1], ⊤, Λ[n + 1, 0]⟩), x = 0 := by
  suffices Λ[n + 1, 0] = fan (n + 1) 0 by rw [this]; exact fan_zero (Nat.zero_le _)
  ext ⟨⟨k⟩⟩ x
  rw [mem_horn_iff_notMem_range]
  refine ⟨fun ⟨j, a, b⟩ => .inr ⟨j, Fin.pos_of_ne_zero a, by omega, fun c e => b ⟨c, Fin.ext e⟩⟩, ?_⟩
  rintro (e | ⟨j, a, b, e⟩)
  · exact ⟨1, by simp, fun ⟨c, k⟩ => zero_ne_one ((e c).symm.trans (congrArg Fin.val k))⟩
  · exact ⟨⟨j, by omega⟩, Fin.ne_of_val_ne a.ne', fun ⟨c, k⟩ => e c (congrArg Fin.val k)⟩

def fc (j : Fin (n + 2)) : (Δ[n + 1] : SSet.{0}) _⦋n⦌ := stdSimplex.objEquiv.symm (SimplexCategory.δ j)
theorem mem_skeleton_or_eq_fc (x : (Δ[n + 1] : SSet.{0}) _⦋n⦌) : x ∈ (Δ[n + 1].skeleton n).obj _ ∨ ∃ j, x = fc j := (em _).imp mem_sk.2 fun m =>
  have := (stdSimplex.mem_nonDegenerate_iff_mono x).1 m
  (SimplexCategory.eq_δ_of_mono (stdSimplex.objEquiv x)).imp fun _ e => ULift.ext _ _ e
theorem seq_disc {A : (Δ[n + 1] : SSet.{0}).Subcomplex} (l : A ≤ Δ[n + 1].skeleton (n + 1)) :
    Seq (inc (le_top (a := fil ⊥ (n + 1))) (le_refl A)) (Δ[n + 1].skeleton (n + 1)) := seq_inc _ l (sup_le bot_le le_rfl) (le_sup_of_le_right le_sup_right)
theorem fil_bot_le : fil ⊥ n ≤ Y.skeleton (n + 1) := sup_le bot_le (Y.skeleton.monotone n.le_succ)

theorem addition (y : G h (i + 1) (disc (n + 1))) : ∃ a, (seq_disc fil_bot_le).d y = ∑ j : Fin (n + 2), (-1) ^ j.1 • cm ⊥ (fc j) a := by
  have g (x : G h i (lay (Y := Δ[n + 1]) ⊥ n)) : ∃ a : Fin (n + 2) → G h i (disc n), x = ∑ j, cm ⊥ (fc j) (a j) := by
    obtain ⟨c, rfl⟩ := Φ_surj _ x
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add c d u v => obtain ⟨a, u⟩ := u; obtain ⟨b, v⟩ := v; exact ⟨a + b, by simp only [map_add, u, v, Pi.add_apply, Finset.sum_add_distrib]⟩
    | single σ a =>
      rw [Φ_single]
      obtain m | ⟨j, rfl⟩ := mem_skeleton_or_eq_fc σ
      · exact ⟨0, (cell_zero (P := lay ⊥ n) (.inr m) a).trans (by simp)⟩
      · exact ⟨Pi.single j a, by rw [Fintype.sum_eq_single j fun k e => by simp [e], Pi.single_eq_same]⟩
  obtain ⟨a, e⟩ := g ((seq_disc fil_bot_le).d y)
  refine ⟨a 0, e.trans (Finset.sum_congr rfl fun j _ => .trans (congrArg _ ?_) (map_zsmul ..))⟩
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    let o : (Δ[n] : SSet.{0}) _⦋n⦌ := ULift.up (𝟙 _)
    let u : Hom ⟨Δ[n + 1], ⊤, fil ⊥ n⟩ (disc n) := ⟨SSet.yonedaEquiv.symm (Δ[n].σ j o), le_top, sup_le bot_le (sk_map _ le_rfl)⟩
    let c (σ) : G h i _ →+ _ := (cell (disc n) le_rfl σ trivial).m
    have z := congrArg u.m ((seq_disc fil_bot_le).m_d y)
    rw [m_m, e, map_sum, map_zero] at z
    replace z : ∑ k, c (Δ[n].δ k (Δ[n].σ j o)) (a k) = 0 := by
      rw [← z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cm, m_cell (R := disc n) _ le_rfl]; rfl
    have one (x) : c o x = x := m_id' (P := disc n) (fun _ y _ => ULift.ext _ _ (Category.comp_id y.down)) x
    rw [Fintype.sum_eq_add j.castSucc j.succ Fin.castSucc_lt_succ.ne fun k hk => cell_zero (P := disc n) (δσ_mem o hk) _,
      δ_comp_σ_self_apply, δ_comp_σ_succ_apply, one, one, ih (by simp)] at z
    simp [eq_neg_of_add_eq_zero_right z, pow_succ]

theorem range_le_sk (f : X ⟶ Y) (n) [X.HasDimensionLT n] : Subcomplex.range f ≤ Y.skeleton n :=
  (Subcomplex.preimage_eq_top_iff _ _).1 ((Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2 fun _ l _ _ => Y.mem_skeleton _ l)

variable (h i n) in
theorem d_Φ : ∃ t : G h (i + 1) (disc (n + 1)) →+ G h i (disc n), Bijective t ∧
    ∀ c, (triple (fil_le A) (fil_le A)).d (Φ A c) = Φ A (bd (mapRange t t.map_zero c)) := by
  have lo : Δ[n + 1].skeleton n ≤ horn.{0} (n + 1) 0 := sk_le fun k l x => by rw [horn_obj_eq_univ 0 k]; trivial
  have s := seq_disc (A := Λ[n + 1, 0]) fun k x m => range_le_sk Λ[n + 1, 0].ι (n + 1) k ⟨⟨x, m⟩, rfl⟩
  have b : Bijective (s.d (h := h) (i := i)) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x z => by obtain ⟨y, rfl⟩ := s.ex₃ x z; rw [horn_zero _ y, map_zero], fun x => s.ex₁ x (horn_zero _ _)⟩
  let P : Pair := ⟨Δ[n + 1], fil ⊥ (n + 1), Λ[n + 1, 0]⟩
  have mem (j) : fc j ∈ P.A.obj _ ↔ j ≠ 0 := objEquiv_symm_δ_mem_horn_iff j 0
  let e := AddEquiv.ofBijective _ (cell_bij (h := h) (i := i) (P := P) (a := lo) (σ := fc 0) (b := .inr (Δ[n + 1].mem_skeleton _)) (fun m => (mem 0).1 m rfl)
    (fil_succ_le _ (le_sup_of_le_left (sup_le bot_le lo)) fun x => by
      obtain m | ⟨j, rfl⟩ := mem_skeleton_or_eq_fc x
      exacts [.inl (lo _ m), (ne_or_eq j 0).imp (mem j).2 (by rintro rfl; exact Subcomplex.mem_ofSimplex_obj _)]))
  refine ⟨e.symm.toAddMonoidHom.comp s.d, e.symm.bijective.comp b, fun c => ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, mapRange_zero]
  | add c d u v => simp only [map_add, mapRange_add', u, v]
  | single σ y =>
    obtain ⟨a, ha⟩ := addition y
    have k : e.symm.toAddMonoidHom.comp s.d y = a := e.symm_apply_eq.2 <| by
      let u : Hom (lay (Y := Δ[n + 1]) ⊥ n) P := inc le_rfl (sup_le bot_le lo)
      have := (seq_disc fil_bot_le).natural s u (inc le_rfl le_rfl) u.hA rfl y
      rw [m_id rfl, ha, map_sum, Fintype.sum_eq_single 0 fun j l => by rw [map_zsmul, cm, m_cell u lo, cell_zero (by exact (mem j).2 l), smul_zero],
        Fin.val_zero, pow_zero, one_smul] at this
      exact this.trans (m_cell u lo a)
    let u : Hom (lay (Y := Δ[n + 1]) ⊥ n) (lay A n) := ⟨SSet.yonedaEquiv.symm σ, sup_le bot_le (sk_map _ le_sup_right), sup_le bot_le (sk_map _ le_sup_right)⟩
    rw [mapRange_single, k, Φ_single, bd_single]
    refine ((seq_disc fil_bot_le).natural (triple (fil_le A) (fil_le A)) u (cell (lay A (n + 1)) _ σ _) u.hA rfl y).trans ?_
    simp only [ha, map_sum, map_zsmul, Φ_single]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (m_cell u le_sup_right a)

theorem vanish (ac : ∀ k < n, Acyc A (ZMod p) k) (x : G h i ⟨Y, fil A n, A⟩) : (inc le_top le_rfl).m x = 0 := by
  induction n with
  | zero => rw [G_zero (by simp) x, map_zero]
  | succ n ih =>
    have s (n) := triple (A := A) le_sup_left (fil_le (n := n) A)
    have s' (n) := triple (fil_le (n := n) A) (fil_le A)
    obtain ⟨c, hc⟩ := Φ_surj A ((s n).pr.m x)
    obtain ⟨b, hb⟩ := (ac n n.lt_succ_self).torsion G_torsion c (by
      rcases n with _ | n
      · trivial
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
      obtain ⟨t, b, e⟩ := d_Φ h i n A
      refine fun σ m => b.1 ?_
      rw [← bd_map, (Φ_eq_zero A).1 _ σ m, map_zero]
      rw [← e, hc, ← (s' n).d_m ((inc le_rfl le_sup_left).m x), m_m]; rfl)
    obtain ⟨t, bi, e⟩ := d_Φ h i n A
    obtain ⟨b, rfl⟩ := mapRange_surjective t t.map_zero bi.2 b
    have k := (s (n + 1)).natural (s' n) (s n).pr (inc le_rfl le_rfl) le_sup_left rfl (Φ A b)
    rw [m_id rfl] at k
    rw [← Φ_eq_zero, map_sub, hc, ← e, k, ← map_sub] at hb
    obtain ⟨y, hy⟩ := (s n).ex₂ _ hb
    have z := congrArg (inc le_top le_rfl).m ((s (n + 1)).m_d (Φ A b))
    rw [m_m, map_zero] at z
    rw [← add_eq_of_eq_sub hy, map_add, m_m]
    exact (congrArg₂ (· + ·) (ih (fun k l => ac k (by omega)) y) z).trans (add_zero 0)

end ArtinAllFields.Tr.CellularHomologyTheory
