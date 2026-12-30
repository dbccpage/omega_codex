import Gln.ArtinConjecture.AllFields.Chains.Shapiro
import Gln.ArtinConjecture.AllFields.Chains.Corestriction
import Gln.ArtinConjecture.AllFields.Chains.BarComparison
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Cx.Bd
open Ch Sys
open ArtinSoluble.Z.K (map_cob cob_congr cob_sum cob_map cob_zero)
variable {R Γ G I A A' W : Type} [CommRing R] [Group Γ] [Group G] [AddCommGroup W] [Module R W] [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] {n : ℤ} (ρ : Representation R Γ W)

def Acyclic : Prop := ∀ (k : ℕ) c, Top.HomotopyCayleyHamilton.dd ρ (k + 1) k c = 0 → ∃ b, Top.HomotopyCayleyHamilton.dd ρ (k + 2) (k + 1) b = c

theorem acyclic_of (e : Γ ≃* G) (h : ∀ σ : Representation ℤ G W, (∀ γ w, σ (e γ) w = ρ γ w) → Vanishes σ 0) : Acyclic ρ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation ℤ Γ W, ∀ γ w, σ γ w = ρ γ w :=
    ⟨⟨⟨fun γ => (ρ γ).restrictScalars ℤ, by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  intro k
  have := (h (σ.comp e.symm.toMonoidHom) (by simp [hσ]) (k + 1) k.succ_pos).of_iso
    (groupHomology.mapIso (A := .of σ) e (.refl ℤ W) (fun g => congrArg σ (e.symm_apply_apply g).symm) _)
  simp only [← Top.HomotopyCayleyHamilton.groupBoundary_congr hσ]
  exact (CategoryTheory.ShortComplex.moduleCat_exact_iff _).1 (((groupHomology.inhomogeneousChains (.of σ)).exactAt_iff' (k + 2) (k + 1) k
    (by simp) (by simp)).1 ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 this))

section blocks
variable {Φ : Sys R Γ I A}

theorem exact_const {e fr} (h : Bar.IsConst Φ ρ e fr) (i : I) (ac : Acyclic ρ) (pos : 0 < n) : ExactAt Φ.Ch n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨n.toNat - 1, by omega⟩
  intro x m c
  obtain ⟨H, -, hH⟩ := h.exists_htpy i
  obtain ⟨b, hb⟩ := ac k _ ((h.toBar_d m).symm.trans (by rw [c, map_zero]))
  exact ⟨h.ofBar i _ b + H x, .trans (by rw [map_add, h.d_ofBar, hb, c, map_zero, add_zero]) (hH _ x m).symm⟩

theorem map_surj {Ψ : Sys R Γ I W} {f} (h : Φ.IsMap Ψ id id f) (su : ∀ s, ∀ w ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = w) : Surjective (Φ.map Ψ id f) :=
  fun x => show x ∈ LinearMap.range _ from Ch.ind (fun s w m => (su s w m).elim fun a u => ⟨Φ.of s a, by rw [h.map_of u.1, u.2, List.map_id]⟩)
    (fun _ _ => add_mem) x

variable (R W) in
def upon (P : Prop) : Submodule R W := (if P then ⊤ else ⊥ : Submodule R W).copy {w | w = 0 ∨ P} (by split_ifs <;> simp [*])

structure Per (act : Γ → I → I) where
  r : I → I → Prop
  symm : ∀ {i j}, r i j → r j i
  trans : ∀ {i j k}, r i j → r j k → r i k
  inv : ∀ γ {i j}, r i j → r (act γ i) (act γ j)

section
variable {act : Γ → I → I} (r q : Per act)
def Per.top : Per act := ⟨fun _ _ => True, id, fun _ => id, fun _ => id⟩
def Per.inf : Per act := ⟨fun i j => r.r i j ∧ q.r i j, And.imp r.symm q.symm, fun u => And.imp (r.trans u.1) (q.trans u.2), fun γ => And.imp (r.inv γ) (q.inv γ)⟩
def Per.All (s : List I) : Prop := ∀ i ∈ s, ∀ j ∈ s, r.r i j
variable {r q} {s t : List I}
theorem Per.all_inf : (r.inf q).All s ↔ r.All s ∧ q.All s := by simp only [All, inf, forall_and]
theorem Per.All.mono (l : t ⊆ s) (h : r.All s) : r.All t := fun _ u _ v => h _ (l u) _ (l v)
theorem Per.All.map (γ) (h : r.All s) : r.All (s.map (act γ)) := List.forall_mem_map.2 fun _ u => List.forall_mem_map.2 fun _ v => r.inv γ (h _ u _ v)
end

def blk {act : Γ → I → I} (r : Per act) (l : List (Per act)) : Sys R Γ I W :=
  ⟨act, fun γ => ρ γ, fun s => upon R W (r.All s), fun s => upon R W (∃ q ∈ l, q.All s)⟩

def Per.StabilisersAcyclic {act : Γ → I → I} (r : Per act) : Prop := ∀ (H : Subgroup Γ) i, (∀ γ ∈ H, r.r (act γ i) i) → Acyclic (ρ.comp H.subtype)

variable (Φ) in
structure IsPt (ev : A → W) (D : List I → Prop) : Prop where
  valid : Φ.Valid
  lin : ∀ s, LinOn (Φ.sub s) ev
  surj : ∀ s w, ∃ a ∈ Φ.sub s, ev a = w
  eqv : ∀ γ s, ∀ a ∈ Φ.sub s, ev (Φ.ρ γ a) = ρ γ (ev a)
  null : ∀ s, ∀ a ∈ Φ.sub s, a ∈ Φ.null s ↔ ev a = 0 ∨ D s

variable (v : Φ.Valid) (r q : Per Φ.act) (l : List (Per Φ.act))
include v

theorem valid_blk : (blk ρ r l).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun γ => (ρ γ).isLinear, by simp [blk], by simp [blk], fun _ _ _ u _ => Or.imp_right (.mono u),
    fun _ _ _ u _ => Or.imp_right (.imp fun _ => .imp_right (.mono u)), fun γ _ _ => Or.imp (fun e => e ▸ (ρ γ).map_zero) (.map γ),
    fun γ _ _ => Or.imp (fun e => e ▸ (ρ γ).map_zero) (.imp fun _ => .imp_right (.map γ))⟩

theorem exists_proj (ac : r.StabilisersAcyclic ρ) (pos : 0 < n) (i : I) (ii : r.r i i) : ∃ e : Module.End R (blk ρ r []).Ch, (∀ x ∈ DifferentialGrading.X n, d x = 0 → ∃ y, d y = e x) ∧
    ∀ s, r.All s → ∀ j ∈ s, ∀ w, e (Sys.of _ s w) = if ∃ γ, r.r (Φ.act γ j) i then Sys.of _ s w else 0 := by
  obtain ⟨H, hH⟩ : ∃ H : Subgroup Γ, ∀ γ, γ ∈ H ↔ r.r (Φ.act γ i) i :=
    ⟨⟨⟨⟨{γ | r.r (Φ.act γ i) i}, fun {γ _} a b => by rw [Set.mem_setOf, v.act_mul]; exact r.trans (r.inv γ b) a⟩, by simpa [v.act_one]⟩,
      fun {γ} a => by simpa [← v.act_mul, v.act_one] using r.symm (r.inv γ⁻¹ a)⟩, fun _ => .rfl⟩
  have vb := valid_blk ρ v r []
  obtain ⟨fr, hfr⟩ := (v.res H.subtype H.subtype_injective).exists_coord
  let Ψ : Sys R H I W := ⟨fun γ => Φ.act γ, fun γ => ρ γ, fun _ => ⊤, fun _ => ⊥⟩
  have c : Bar.IsConst Ψ (ρ.comp H.subtype) .id fr := ⟨v.act_one, fun _ _ => v.act_mul _ _, hfr, fun γ => (ρ γ).isLinear, vb.ρ_one,
    fun γ δ => vb.ρ_mul γ δ, injective_id, fun _ a => iff_of_true trivial ⟨a, rfl⟩, fun _ _ => id, fun _ _ => rfl⟩
  have st (γ : H) (j) : r.r (Φ.act γ j) i ↔ r.r j i := by
    have (γ : H) {j} (u : r.r j i) := r.trans (r.inv γ u) ((hH _).1 γ.2)
    exact ⟨fun u => by simpa [← v.act_mul, v.act_one] using this γ⁻¹ u, this γ⟩
  have ι : Ψ.IsMap (blk ρ r []) (↑) (fun j => if r.r j i then j else Φ.act (fr j) i) id := by
    refine ⟨fun γ j => ?_, fun _ _ => Corestriction₄.linOn_id, fun _ _ _ _ _ => rfl, fun s _ _ _ => .inr ?_, fun _ _ _ _ => .inl⟩
    · rw [apply_ite ((blk ρ r []).act γ)]
      exact if_congr (st γ j) rfl ((congrArg (fun δ : H => Φ.act δ i) (hfr γ j)).trans (v.act_mul ..))
    · have (j : I) : r.r (if r.r j i then j else Φ.act (fr j) i) i := by split_ifs with u; exacts [u, (st _ _).2 ii]
      exact List.forall_mem_map.2 fun j _ => List.forall_mem_map.2 fun k _ => r.trans (this j) (r.symm (this k))
  obtain ⟨η, yes, no⟩ : ∃ η : List I → W → Ψ.Ch, (∀ γ s, (∀ j ∈ s, r.r (Φ.act γ j) i) → ∀ w, η s w = Ψ.of (s.map (Φ.act γ)) (ρ γ w)) ∧
      ∀ s, (¬ ∃ γ, ∀ j ∈ s, r.r (Φ.act γ j) i) → ∀ w, η s w = 0 := by
    refine ⟨fun s w => if h : ∃ γ, ∀ j ∈ s, r.r (Φ.act γ j) i then Ψ.of (s.map (Φ.act h.choose)) (ρ h.choose w) else 0, fun γ s u w => ?_, fun _ u _ => dif_neg u⟩
    have h : ∃ γ, ∀ j ∈ s, r.r (Φ.act γ j) i := ⟨γ, u⟩
    refine (dif_pos h).trans ?_
    have k := h.choose_spec
    generalize h.choose = δ at k
    obtain ⟨δ, rfl⟩ := mul_right_surjective γ δ
    rcases s with _ | ⟨j, s⟩
    · simp
    rw [← v.list_mul, map_mul]
    exact Shapiro.of_act c.valid ⟨δ, (hH _).2 (r.trans (r.symm (r.inv δ (u j (by simp)))) (v.act_mul .. ▸ k j (by simp)))⟩ _ _
  have nil (w) : η [] w = 0 := (yes 1 [] (by simp) w).trans of_nil
  have lin (s) : LinOn ((blk ρ r []).sub s) (η s) := .of_comb fun t a _ b _ => by
    obtain ⟨γ, u⟩ | u := em (∃ γ, ∀ j ∈ s, r.r (Φ.act γ j) i)
    · simp only [yes γ s u, map_add, map_smul]; exact (Ψ.isCo_of.lin _).comb t trivial trivial
    · simp [no s u]
  have all {s j γ} (a : r.All s) (m : j ∈ s) (u : r.r (Φ.act γ j) i) : ∀ k ∈ s, r.r (Φ.act γ k) i := fun k hk => r.trans (r.inv γ (a k hk j m)) u
  have co : (blk ρ r []).IsCo η := by
    refine ⟨nil, lin, fun s w _ z => by rw [Or.resolve_right z (by simp), (lin s).zero], fun δ s w _ _ => ?_⟩
    obtain ⟨γ, u⟩ | u := em (∃ γ, ∀ j ∈ s, r.r (Φ.act γ j) i)
    · rw [yes γ s u, yes (γ * δ⁻¹) _ (by simpa [blk, ← v.act_mul] using u)]
      exact congrArg₂ _ (by simp [blk, ← v.act_mul]) (by simp [blk])
    · rw [no s u, no _ fun ⟨γ, k⟩ => u ⟨γ * δ, by simpa [blk, v.act_mul] using k⟩]
  have κ : IsHom 0 ((blk ρ r []).desc η) := by
    refine co.isHom vb (fun s w _ => ?_) fun s _ w m => ?_ <;> obtain ⟨γ, u⟩ | u := em (∃ γ, ∀ j ∈ s, r.r (Φ.act γ j) i)
    · rw [yes γ s u]; exact of_mem (by simp)
    · rw [no s u]; exact zero_mem _
    · rw [yes γ s u, c.valid.d_of trivial, cob_map]
      exact cob_congr fun t l _ => (yes γ t (fun j m => u j (l m)) w).symm
    · rw [no s u, map_zero, ← cob_zero (s := s) (A := Ψ.Ch)]
      refine cob_congr fun t l _ => .symm ?_
      obtain rfl | m := m
      · exact (lin t).zero
      rcases t with _ | ⟨j, t⟩
      exacts [nil w, no _ (fun ⟨γ, k⟩ => u ⟨γ, all m (l (by simp)) (k j (by simp))⟩) w]
  refine ⟨Ψ.map _ (fun j => if r.r j i then j else Φ.act (fr j) i) id ∘ₗ (blk ρ r []).desc η, fun x m z => ?_, fun s a j m w => ?_⟩
  · obtain ⟨y, hy⟩ := exact_const _ c i (ac H i fun γ => (hH γ).1) pos _ (add_zero n ▸ κ.deg m) (by rw [κ.comm, z, map_zero])
    exact ⟨_, ((ι.isHom c.valid vb).comm y).trans (congrArg _ hy)⟩
  rw [LinearMap.comp_apply, co.desc_of (.inr a)]
  by_cases u : ∃ γ, r.r (Φ.act γ j) i
  · rw [if_pos u]
    obtain ⟨γ, u⟩ := u
    rw [yes γ s (all a m u), ι.map_of trivial, List.map_map, ← Shapiro.of_act vb γ s w]
    exact congrArg₂ _ (List.map_congr_left fun k hk => if_pos (all a m u k hk)) rfl
  · rw [if_neg u, no s fun k => u (k.imp fun _ k => k j m), map_zero]

theorem exact_nil (ac : r.StabilisersAcyclic ρ) (pos : 0 < n) : ExactAt (blk ρ r []).Ch n := by
  choose! e e1 e2 using exists_proj ρ v r ac pos
  let P (T : Finset I) : Submodule R (blk ρ r []).Ch := .span R {x | ∃ j ∈ T, ∃ s w, r.All s ∧ j ∈ s ∧ Sys.of _ s w = x}
  have mono : Monotone P := fun _ _ l => Submodule.span_mono fun _ => .imp fun _ => .imp_left (l ·)
  have dg := (valid_blk ρ v r []).isDifferentialGraded₂
  intro x
  obtain ⟨T, hT⟩ : ∃ T, x ∈ P T := Ch.ind' ⟨∅, zero_mem _⟩ (fun s ne w m => ⟨{s.head ne}, Or.elim m (fun z => by simp [z])
    fun a => Submodule.subset_span ⟨_, Finset.mem_singleton_self _, s, w, a, List.head_mem ne, rfl⟩⟩)
    (fun _ _ ⟨T, u⟩ ⟨T', u'⟩ => ⟨T ⊔ T', add_mem (mono le_sup_left u) (mono le_sup_right u')⟩) x
  induction T using Finset.induction generalizing x with
  | empty => exact fun _ _ => ⟨0, by simpa [P, eq_comm] using hT⟩
  | insert i T _ ih =>
    by_cases ii : r.r i i
    swap
    · refine ih x (Submodule.span_mono ?_ hT)
      rintro _ ⟨j, m, s, w, a, u, rfl⟩
      exact ⟨j, (Finset.mem_insert.1 m).resolve_left fun k => ii (k ▸ a j u j u), s, w, a, u, rfl⟩
    intro m c
    have : P (insert i T) ≤ (P T).comap (1 - e i) := Submodule.span_le.2 (by
      rintro _ ⟨j, m, s, w, a, u, rfl⟩
      change Sys.of _ s w - e i _ ∈ P T
      rw [e2 i ii s a j u]
      split_ifs with k
      · simp
      exact Submodule.subset_span ⟨j, (Finset.mem_insert.1 m).resolve_left fun z => k ⟨1, by rwa [z, v.act_one]⟩, s, w, a, u, by simp⟩)
    obtain ⟨y, hy⟩ := e1 i ii x m c
    obtain ⟨z, hz⟩ := ih (x - e i x) (this hT) (sub_mem m (mem_of_deg (Φ := blk ρ r []) (e i) (fun s w a len => Or.elim a (fun z => by simp [z]) fun a => by
      obtain ⟨j, u⟩ := List.exists_mem_of_length_pos (l := s) (by omega)
      rw [e2 i ii s a j u]; split_ifs; exacts [of_mem len, zero_mem _]) m)) (by rw [map_sub, ← hy, dg.dd, c, sub_zero])
    exact ⟨y + z, by rw [map_add, hy, hz, add_sub_cancel]⟩

theorem exact_cons (h : ExactAt (blk ρ r l).Ch n) (k : ExactAt (blk ρ (r.inf q) l).Ch (n - 1)) : ExactAt (blk ρ r (q :: l)).Ch n := by
  have V := valid_blk ρ v
  have mi : (blk ρ (r.inf q) l).IsMap (blk ρ r l) id id id := ⟨fun _ _ => rfl, fun _ _ => Corestriction₄.linOn_id, fun _ _ _ _ _ => rfl,
    fun s _ _ m => by rw [List.map_id]; exact Or.imp_right (Per.all_inf.1 · |>.1) m, fun s _ _ _ m => by rw [List.map_id]; exact m⟩
  have mp : (blk ρ r l).IsMap (blk ρ r (q :: l)) id id id := ⟨fun _ _ => rfl, fun _ _ => Corestriction₄.linOn_id, fun _ _ _ _ _ => rfl,
    fun s _ _ m => by rw [List.map_id]; exact m, fun s _ _ _ m => by rw [List.map_id]; exact Or.imp_right (.imp fun _ => .imp_left (.tail _)) m⟩
  have hi := mi.isHom (V _ _) (V _ _)
  have hp := mp.isHom (V _ _) (V _ _)
  have inj := Corestriction₄.map_injective mi (V _ _) (V _ _) (fun s t γ _ _ e => ⟨γ, by simpa [blk] using e⟩) fun s _ _ m => by rwa [List.map_id] at m
  have su := map_surj mp fun _ w m => ⟨w, m, rfl⟩
  have ex := (mp.ker (V _ _) (V _ _)).trans_le (c := LinearMap.range ((blk ρ (r.inf q) l).map _ id id)) (Submodule.span_le.2 (by
    rintro _ ⟨s, w, a, z, rfl⟩
    by_cases u : w ∈ (blk ρ r l).null s
    · rw [of_null u]; exact zero_mem _
    obtain ⟨u, u'⟩ := not_or.1 u
    exact ⟨Sys.of _ s w, (mi.map_of (.inr (Per.all_inf.2 ⟨Or.resolve_left a u,
      ((List.exists_mem_cons_iff ..).1 (Or.resolve_left z u)).resolve_right u'⟩))).trans (by simp)⟩))
  have zero (x) : (blk ρ r l).map (blk ρ r (q :: l)) id id ((blk ρ (r.inf q) l).map _ id id x) = 0 := Ch.ind' (by simp) (fun s ne w m => by
    rw [mi.map_of m, mp.map_of (mi.sub s ne w m), List.map_id, List.map_id]
    exact of_null (Or.imp_right (fun a => ⟨q, .head _, (Per.all_inf.1 a).2⟩) m)) (by simp +contextual) x
  generalize (blk ρ r l).map (blk ρ r (q :: l)) id id = π at *
  generalize (blk ρ (r.inf q) l).map (blk ρ r l) id id = ι at *
  have dg := fun r l => (V r l).isDifferentialGraded₂
  intro x m c
  obtain ⟨y, my, rfl⟩ : ∃ y ∈ DifferentialGrading.X n, π y = x := (su x).elim fun y e =>
    ⟨_, (dg _ _).part_mem n y, by rw [hp.deg.map_part _ (dg _ _), e, add_zero, IsDifferentialGraded.part_self _ m]⟩
  obtain ⟨z, mz, e⟩ : ∃ z ∈ DifferentialGrading.X (n - 1), ι z = d y := (ex ((hp.comm y).symm.trans c)).elim fun z e =>
    ⟨_, (dg _ _).part_mem _ z, by rw [hi.deg.map_part _ (dg _ _), e, add_zero, IsDifferentialGraded.part_self _ ((dg _ _).d_mem my)]⟩
  obtain ⟨w, mw, rfl⟩ := (dg _ _).exists_homog mz (k z mz (inj (by rw [← hi.comm, e, (dg _ _).dd, map_zero])))
  obtain ⟨u, hu⟩ := h (y - ι w) (sub_mem my (by simpa using hi.deg mw)) (by rw [map_sub, hi.comm, e, sub_self])
  exact ⟨π u, by rw [hp.comm, hu, map_sub, zero, sub_zero]⟩

theorem exact_blk (ac : r.StabilisersAcyclic ρ) (lt : l.length < n) : ExactAt (blk ρ r l).Ch n := by
  induction l generalizing r n with
  | nil => exact exact_nil ρ v r ac lt
  | cons q l ih =>
    rw [List.length_cons] at lt
    exact exact_cons ρ v r q l (ih r ac (by omega)) (ih _ (fun H i u => ac H i fun γ m => (u γ m).1) (by omega))

theorem exact_append (l' : List (Per Φ.act)) (ac : ∀ q ∈ l', q.StabilisersAcyclic ρ) (lt : (l' ++ l).length < n) (h : ExactAt (blk ρ r l).Ch n) :
    ExactAt (blk ρ r (l' ++ l)).Ch n := by
  induction l' with
  | nil => exact h
  | cons q l' ih =>
    rw [List.cons_append, List.length_cons] at lt
    exact exact_cons ρ v r q (l' ++ l) (ih (fun _ m => ac _ (.tail _ m)) (by omega))
      (exact_blk ρ v _ _ (fun H i u => ac q (.head _) H i fun γ m => (u γ m).2) (by omega))

variable {ρ} in
theorem IsPt.exactAt_iff {Ψ : Sys R Γ I A'} {ev D} (h : IsPt ρ Ψ ev D) (act : Ψ.act = Φ.act) (hD : ∀ s, s ≠ [] → ((∃ q ∈ l, q.All s) ↔ D s)) :
    ExactAt Ψ.Ch n ↔ ExactAt (blk ρ .top l).Ch n := by
  have w := valid_blk ρ v .top l
  have m : Ψ.IsMap (blk ρ .top l) id id ev := ⟨congrFun₂ act, fun s _ => h.lin s, fun γ s _ => h.eqv γ s, fun _ _ _ _ => .inr fun _ _ _ _ => trivial,
    fun s ne a m z => by rw [List.map_id]; exact ((h.null s a m).1 z).imp_right (hD s ne).2⟩
  have hom := m.isHom h.valid w
  have su := map_surj m fun s w _ => h.surj s w
  have inj := LinearMap.ker_eq_bot.1 ((m.ker h.valid w).trans (Submodule.span_eq_bot.2 (by
    rintro _ ⟨s, a, m, z, rfl⟩
    exact of_eq_zero ((em _).imp_right fun ne => .inr ((h.null s a m).2 (Or.imp_right (hD s ne).1 z))))))
  simpa using IsQuasiIsomorphism.exactAt_iff ⟨fun x => su.forall.2 fun y _ e => ⟨y, inj ((hom.comm y).symm.trans e)⟩,
    su.forall.2 fun x c => ⟨x, 0, inj (by rw [← hom.comm, c, map_zero]), by simp⟩⟩ hom h.valid.isDifferentialGraded₂ w.isDifferentialGraded₂ n
end blocks

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {ι : Γ → GeneralLinearOver K N} {Φ : Sys R Γ (SubspaceFlagVertex K N) A} (act : Φ.act = fun γ i => ι γ • i)
  {P Q : Set (CoordSubspace K N)}

theorem finrank_move (γ : GeneralLinearOver K N) (F : CoordSubspace K N) : Module.finrank K (CoordSubspace.move γ F) = Module.finrank K F :=
  (F.equivMapOfInjective _ (Matrix.mulVec_injective_of_isUnit γ.isUnit : Injective γ.val.mulVecLin)).finrank_eq.symm

theorem eq_of_finrank {i : SubspaceFlagVertex K N} {F F'} (h : F ∈ i.fl) (h' : F' ∈ i.fl) (e : Module.finrank K F = Module.finrank K F') : F = F' :=
  (i.chain.total h h').elim (Submodule.eq_of_le_of_finrank_eq · e) fun l => (Submodule.eq_of_le_of_finrank_eq l e.symm).symm

include act

theorem exists_list (st : ∀ γ, ∀ F ∈ P, CoordSubspace.move (ι γ) F ∈ P) : ∃ l : List (Per Φ.act), l.length = N + 1 ∧
    (∀ s, s ≠ [] → ((∃ q ∈ l, q.All s) ↔ ∃ F ∈ P, Shares s F)) ∧
    ∀ q ∈ l, ∀ (H : Subgroup Γ) i, (∀ γ ∈ H, q.r (Φ.act γ i) i) → ∃ F ∈ P, ∀ γ ∈ H, CoordSubspace.move (ι γ) F = F := by
  rw [act]
  refine ⟨(List.range (N + 1)).map fun k => ⟨fun i j => ∃ F ∈ P, Module.finrank K F = k ∧ F ∈ i.fl ∧ F ∈ j.fl, fun ⟨F, m, e, u⟩ => ⟨F, m, e, u.symm⟩,
    fun ⟨F, m, e, u⟩ ⟨F', _, e', u'⟩ => ⟨F, m, e, u.1, eq_of_finrank u.2 u'.1 (e.trans e'.symm) ▸ u'.2⟩,
    fun γ _ _ ⟨F, m, e, u⟩ => ⟨_, st γ F m, (finrank_move _ _).trans e, ⟨F, u.1, rfl⟩, F, u.2, rfl⟩⟩, by simp, fun s ne => ⟨?_, ?_⟩,
    List.forall_mem_map.2 fun k _ H i h => ?_⟩
  · rintro ⟨q, m, a⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
    obtain ⟨F, m, e, u, -⟩ := a _ (List.head_mem ne) _ (List.head_mem ne)
    refine ⟨F, m, fun j hj => ?_⟩
    obtain ⟨F', -, e', u'⟩ := a _ (List.head_mem ne) j hj
    exact eq_of_finrank u u'.1 (e.trans e'.symm) ▸ u'.2
  · rintro ⟨F, m, u⟩
    exact ⟨_, List.mem_map_of_mem (a := Module.finrank K F) (by simpa using F.finrank_le), fun i hi j hj => ⟨F, m, rfl, u i hi, u j hj⟩⟩
  · obtain ⟨F, m, e, -, u⟩ := h 1 H.one_mem
    refine ⟨F, m, fun γ hγ => ?_⟩
    obtain ⟨F', -, e', u'⟩ := h γ hγ
    obtain rfl := eq_of_finrank u u'.2 (e.trans e'.symm)
    exact eq_of_finrank (i := ι γ • i) ⟨F, u, rfl⟩ u'.1 (finrank_move _ _)

variable {ρ}

theorem IsPt.exactAt {ev} (h : IsPt ρ Φ ev fun s => ∃ F ∈ P, Shares s F) (st : ∀ γ, ∀ F ∈ P, CoordSubspace.move (ι γ) F ∈ P)
    (ac : ∀ H : Subgroup Γ, Acyclic (ρ.comp H.subtype)) (lt : N + 1 < n) : ExactAt Φ.Ch n := by
  obtain ⟨l, len, sh, -⟩ := exists_list act st
  exact (h.exactAt_iff h.valid l rfl sh).2 (exact_blk ρ h.valid _ l (fun H _ _ => ac H) (by omega))

theorem IsPt.exactAt_rel {Ψ : Sys R Γ (SubspaceFlagVertex K N) A'} {ev ev'} (h : IsPt ρ Φ ev fun s => ∃ F ∈ P ∪ Q, Shares s F)
    (k : IsPt ρ Ψ ev' fun s => ∃ F ∈ Q, Shares s F) (act' : Ψ.act = Φ.act) (stP : ∀ γ, ∀ F ∈ P, CoordSubspace.move (ι γ) F ∈ P)
    (stQ : ∀ γ, ∀ F ∈ Q, CoordSubspace.move (ι γ) F ∈ Q) (ac : ∀ F ∈ P, ∀ H : Subgroup Γ, (∀ γ ∈ H, CoordSubspace.move (ι γ) F = F) → Acyclic (ρ.comp H.subtype))
    (lt : 2 * N + 2 < n) (ex : ExactAt Ψ.Ch n) : ExactAt Φ.Ch n := by
  obtain ⟨l, len, sh, -⟩ := exists_list act stQ
  obtain ⟨l', len', sh', fix⟩ := exists_list act stP
  exact (h.exactAt_iff h.valid (l' ++ l) rfl fun s ne => by simp only [List.mem_append, Set.mem_union, or_and_right, exists_or, sh s ne, sh' s ne]).2
    (exact_append ρ h.valid _ l l' (fun q m H i u => (fix q m H i u).elim fun F u => ac F u.1 H u.2) (by rw [List.length_append]; omega)
      ((k.exactAt_iff h.valid l act' sh).1 ex))

end ArtinAllFields.Cx.Bd
