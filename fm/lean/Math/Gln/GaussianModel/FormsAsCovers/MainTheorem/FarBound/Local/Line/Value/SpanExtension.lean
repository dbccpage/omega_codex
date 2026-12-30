import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Function
open Transport.Frame (rowModuleFunctor points pointsIso)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem box_induction {P : (ι → ℕ) → Prop} (D : ℕ) (base : ∀ n, (∀ i, n i ≤ D) → P n) {top} (step : ∀ n i, D ≤ n i → n + Pi.single i 1 ≤ top → P n → P (n + Pi.single i 1))
    (n) (le : n ≤ top) : P n := by
  induction n using WellFoundedLT.induction with | _ n ih
  by_cases! h : ∀ i, n i ≤ D; · exact base n h
  obtain ⟨i, h⟩ := h
  obtain ⟨n, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ n from fun j => by grind)
  exact step n i (by simp at h; omega) le (ih n (lt_add_of_pos_right _ (by simp)) (le_self_add.trans le))

theorem box_le {b : (ι → ℕ) → ℝ} {C e : ℝ} {top} (one : 1 ≤ top) (base : ∀ n ≤ 1, b n ≤ e)
    (step : ∀ n ≤ top, ∀ i e, b (update n i 0) ≤ e → b (update n i 1) ≤ e → b n ≤ C * e) : b top ≤ C ^ Fintype.card ι * e := by
  suffices ∀ s : Finset ι, ∀ n ≤ top, (∀ i ∉ s, n i ≤ 1) → b n ≤ C ^ #s * e from this univ top le_rfl (by simp)
  intro s
  induction s using Finset.cons_induction with
  | empty => exact fun n _ h => by simpa using base n fun i => h i (by simp)
  | cons i s new ih =>
    intro n le h
    have (j) (l : j ≤ 1) := ih (update n i j) (update_le_iff.2 ⟨l.trans (one i), fun j _ => le j⟩) (by grind)
    rw [card_cons, pow_succ', mul_assoc]; exact step n le i _ (this 0 zero_le_one) (this 1 le_rfl)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {R : Type} [Ring R] {a b c g : G} {s x y : B}

section
variable {Z E A : GrMod 𝒜 (ModuleCat.{0} R)} (w : Z ⟶ E) (p : E ⟶ A)

def grown (b c : G) : Submodule R (E.obj c) := ⨆ s ∈ 𝒜 (c - b), (w.app b ≫ E.act b c s).hom.range

variable (𝒜) in
def Generates (x y : B) (a : G) (g : G) : Prop := ∀ s ∈ 𝒜 (a + g), ∃ p ∈ 𝒜 a, ∃ q ∈ 𝒜 a, x * p + y * q = s

variable (A) in
structure IsFreeAt (x y : B) (c g : G) : Prop where
  join (v : A.obj (c + g)) : ∃ p q, A.act c _ x p + A.act c _ y q = v
  meet {p q : A.obj (c + g)} : A.act _ (c + g + g) x p + A.act _ _ y q = 0 → ∃ r, A.act c _ y r = -p ∧ A.act c _ x r = q

variable {w p}

theorem mem_grown (s v) : E.act b c s (w.app b v) ∈ grown w b c := by
  rw [← E.act_decompose]; exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (SetLike.coe_mem _) ⟨v, rfl⟩)

theorem grown_le {U : Submodule R (E.obj c)} (h : ∀ s ∈ 𝒜 (c - b), ∀ v, E.act b c s (w.app b v) ∈ U) : grown w b c ≤ U := iSup₂_le fun s m _ ⟨v, e⟩ => e ▸ h s m v

variable {x : B} in
theorem act_twice (m : s ∈ 𝒜 (b - a)) (v) : E.act b c x (E.act a b s v) = E.act a c (x * s) v := congr($(E.act_comp m c x) v)

theorem app_act (v) : p.app b (E.act a b s v) = A.act a b s (p.app a v) := congr($(p.comm a b s) v)

theorem act_grown {v} (m : v ∈ grown w b c) (a s) : E.act c a s v ∈ grown w b a :=
  grown_le (U := (grown w b a).comap (E.act c a s).hom) (fun t m v => Submodule.mem_comap.2 ((act_twice (E := E) m _).symm.subst (motive := (· ∈ grown w b a)) (mem_grown (s * t) v))) m

theorem grown_le_range : grown w b c ≤ (w.app c).hom.range := grown_le fun _ _ v => ⟨_, app_act v⟩

theorem Generates.split (h : Generates 𝒜 x y (c - b) g) {v} (m : v ∈ grown w b (c + g)) : ∃ p ∈ grown w b c, ∃ q ∈ grown w b c, E.act c _ x p + E.act c _ y q = v := by
  have := grown_le (U := (grown w b c).map (E.act c (c + g) x).hom ⊔ (grown w b c).map (E.act c _ y).hom) (fun s k v => ?_) m
  · obtain ⟨_, ⟨p, m, rfl⟩, _, ⟨q, n, rfl⟩, e⟩ := Submodule.mem_sup.1 this; exact ⟨p, m, q, n, e⟩
  obtain ⟨p, m, q, n, rfl⟩ := h s (add_sub_right_comm c g b ▸ k)
  exact Submodule.mem_sup.2 ⟨_, ⟨_, mem_grown p v, act_twice m _⟩, _, ⟨_, mem_grown q v, act_twice n _⟩, by simp⟩

variable {x y : ι → Form 𝒜} (deg : ∀ i, (y i).g = (x i).g) {top : ι → ℕ} {D : ℕ}

def node (x : ι → Form 𝒜) (b : G) (n : ι → ℕ) : G := b + ∑ i, n i • (x i).g

theorem node_add (n i j) : node x b (n + Pi.single i j) = node x b n + j • (x i).g := by simp [node, add_smul, sum_add_distrib, Pi.single_apply, add_assoc]

theorem node_succ (n i) : node x b (n + Pi.single i 1) = node x b n + (x i).g := by rw [node_add, one_smul]

variable (free : ∀ n ≤ top, ∀ i, IsFreeAt A (x i).x (y i).x (node x b n) (x i).g) (onto : Surjective fun v => p.app b (w.app b v))
include free onto

theorem grown_onto : ∀ n ≤ top, ∀ u, ∃ v ∈ grown w b (node x b n), p.app _ v = u := by
  refine box_induction 0 (fun n z => ?_) fun n i _ le h => ?_
  · rw [show node x b n = b by simp_all [node]]
    exact onto.forall.2 fun v => ⟨_, mem_grown 1 v, by rw [E.act_one]; rfl⟩
  rw [node_succ]
  intro u
  obtain ⟨s, t, rfl⟩ := (free n (le_self_add.trans le) i).join u
  obtain ⟨⟨s, m, rfl⟩, t, k, rfl⟩ := And.intro (h s) (h t)
  exact ⟨_, add_mem (act_grown m _ (x i).x) (act_grown k _ (y i).x), by rw [map_add, app_act, app_act]⟩

include deg in
theorem grown_injective (gen : ∀ n i, D < n i → Generates 𝒜 (x i).x (y i).x (node x b n - b) (x i).g ∧ Generates 𝒜 (x i).x (y i).x (node x b n - a) (x i).g)
    (inj : ∀ n, (∀ i, n i ≤ D + 1) → Injective fun v => p.app (node x b n) (w.app _ v)) {n} (le : n ≤ top) : ∀ v ∈ grown w a (node x b n), p.app _ v = 0 → v = 0 := by
  suffices n ≤ top → grown w a (node x b n) ≤ grown w b _ ∧ ∀ v ∈ grown w b (node x b n), p.app _ v = 0 → v = 0 from fun v m => (this le).2 v ((this le).1 m)
  refine box_induction (P := fun n => n ≤ top → grown w a (node x b n) ≤ grown w b _ ∧ ∀ v ∈ grown w b (node x b n), p.app _ v = 0 → v = 0) (D + 1)
    (fun n small le => ?_) (fun n i large le h _ => ?_) n le
  · have key {a u v} (m : u ∈ grown w a (node x b n)) (k : v ∈ grown w b (node x b n)) (e : p.app _ u = p.app _ v) : u = v := by
      obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (grown_le_range m) (grown_le_range k); rw [inj n small e]
    exact ⟨fun v m => (grown_onto free onto n le (p.app _ v)).elim fun _ k => key m k.1 k.2.symm ▸ k.1, fun v m e => key m (zero_mem _) (by simpa)⟩
  obtain ⟨sub, h⟩ := h (le_self_add.trans le)
  rw [node_succ]
  refine ⟨fun v mem => ?_, fun v mem z => ?_⟩
  · obtain ⟨s, m, t, k, rfl⟩ := (gen n i large).2.split mem; exact add_mem (act_grown (sub m) _ _) (act_grown (sub k) _ _)
  obtain ⟨s, m, t, k, rfl⟩ := (gen n i large).1.split mem
  obtain ⟨o, eq⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ n from fun j => by rw [Pi.single_apply]; split; exacts [by subst j; exact le_add_self.trans large, zero_le])
  have le : o ≤ top := (eq ▸ le_self_add : o ≤ n).trans (le_self_add.trans le)
  replace eq := (congrArg (node x b) eq).trans (node_succ ..)
  generalize node x b n = c at *
  subst eq
  obtain ⟨u, e, f⟩ := (free o le i).meet (by rwa [map_add, app_act, app_act] at z)
  obtain ⟨u, l, rfl⟩ := grown_onto free onto o le u
  rw [eq_neg_of_add_eq_zero_left (h _ (add_mem m (act_grown l _ (y i).x)) (by rw [map_add, app_act, e, add_neg_cancel])),
    sub_eq_zero.1 (h _ (sub_mem k (act_grown l _ (x i).x)) (by rw [map_sub, app_act, f, sub_self])), map_neg,
    act_twice (by simpa [deg] using (y i).mem), act_twice (by simpa using (x i).mem), (x i).central, neg_add_cancel]

end

variable [BigLength R] {Z M A : GrMod 𝒜 (Spaces R)}

theorem exists_grown (w : Z ⟶ M) (p : M ⟶ A) (b : G) : ∃ (Γ : _) (i : Γ ⟶ M), ∀ c, (∀ {V} (ψ : _ ⟶ V), w.app c ≫ ψ = 0 → i.app c ≫ ψ = 0) ∧
    ((∀ v ∈ grown ((rowModuleFunctor R 𝒜).map w) b c, ((rowModuleFunctor R 𝒜).map p).app c v = 0 → v = 0) → Mono ((i ≫ p).app c)) ∧
    ((∀ u, ∃ v ∈ grown ((rowModuleFunctor R 𝒜).map w) b c, ((rowModuleFunctor R 𝒜).map p).app c v = u) → Epi ((i ≫ p).app c)) := by
  let N : GrMod 𝒜 (ModuleCat.{0} R) := ⟨fun c => .of R (grown ((rowModuleFunctor R 𝒜).map w) b c),
    fun a c => .mk' (fun s => ModuleCat.ofHom ((((rowModuleFunctor R 𝒜).obj M).act a c s).hom.restrict fun _ m => act_grown m c s))
      fun s t => by ext v : 3; exact congr($((((rowModuleFunctor R 𝒜).obj M).act a c).map_add s t) v.1),
    fun m n => by ext v : 3; exact congr($(((rowModuleFunctor R 𝒜).obj M).act_of_ne m n) v.1), fun a => by ext v : 3; exact congr($(((rowModuleFunctor R 𝒜).obj M).act_one a) v.1),
    fun c t m e => by ext v : 3; exact congr($(((rowModuleFunctor R 𝒜).obj M).act_mul c t m e) v.1)⟩
  let φ : N ⟶ (rowModuleFunctor R 𝒜).obj M := ⟨fun _ => ModuleCat.ofHom (Submodule.subtype _), fun _ _ _ => rfl⟩
  have fin c : elen (N.obj c) ≠ ⊤ := have := (ModuleCat.mono_iff_injective (φ.app c)).2 Subtype.val_injective
    ne_top_of_le_ne_top ((Frame.length_gradedPoints_obj M c).trans_ne ENNReal.ofReal_ne_top) (objectLength_le_of_mono (φ.app c))
  let j : N.map (toQuot R) ⟶ M.map (isFinite R).ι := (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map φ ≫ ⟨fun _ => (pointsIso R).inv.app _, fun _ _ _ => (pointsIso R).inv.naturality _⟩
  let i : Rate.Fast.toSpaces.obj ⟨N, fin⟩ ⟶ M := ⟨fun c => ObjectProperty.homMk (j.app c), fun _ _ _ => ObjectProperty.hom_ext _ (j.comm ..)⟩
  have key {c V} (ψ : M.obj c ⟶ V) : (i.app c ≫ ψ).hom = (toQuot R).map (φ.app c ≫ (points R).map ψ.hom) ≫ (pointsIso R).inv.app _ :=
    (Category.assoc ..).trans ((_ ≫= ((pointsIso R).inv.naturality ψ.hom).symm).trans ((toQuot R).map_comp_assoc ..).symm)
  refine ⟨_, i, fun c => ⟨fun ψ z => ObjectProperty.hom_ext _ ((key ψ).trans ?_), fun h => (isFinite R).ι.mono_of_mono_map ?_, fun h => (isFinite R).ι.epi_of_epi_map ?_⟩⟩
  · suffices e : φ.app c ≫ (points R).map ψ.hom = 0 by rw [e, Functor.map_zero, zero_comp]; rfl
    ext v : 2
    obtain ⟨u, e⟩ := grown_le_range v.2
    exact (congrArg ((points R).map ψ.hom).hom e.symm).trans
      congr($((((isFinite R).ι ⋙ points R).map_comp ..).symm.trans ((congrArg _ z).trans (Functor.map_zero ..))) u)
  · have := (ModuleCat.mono_iff_injective (φ.app c ≫ (points R).map (p.app c).hom)).2 ((injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (h v.1 v.2 e))
    change Mono (i.app c ≫ p.app c).hom; rw [key]; exact mono_comp' ((toQuot R).map_mono _) inferInstance
  have := (ModuleCat.epi_iff_surjective (φ.app c ≫ (points R).map (p.app c).hom)).2 fun u => (h u).elim fun v k => ⟨⟨v, k.1⟩, k.2⟩
  change Epi (i.app c ≫ p.app c).hom; rw [key]; exact epi_comp' ((toQuot R).map_epi _) inferInstance

end FormsAsCovers.Summit.Far.Line
