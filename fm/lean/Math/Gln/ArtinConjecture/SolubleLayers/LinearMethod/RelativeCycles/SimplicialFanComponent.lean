import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.ProperOnRays
import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.ConeFan
namespace ArtinSoluble.L.FE.SimplicialFanComponent
open Filter Topology Set ArtinGalois.TFan ArtinGalois.OpenConeFanExistence
open scoped Classical Pointwise
variable {G : Type} [Group G]

theorem exists_reps {α : Type} [MulAction G α] : ∃ γ : α → G, ∀ (g : G) a, γ (g • a) • g • a = γ a • a := by
  choose γ h using fun a => Quotient.mk_out (s := MulAction.orbitRel G α) a
  exact ⟨γ, fun g a => (h _).trans (.trans (congrArg _ (Quotient.sound ⟨g, rfl⟩)) (h a).symm)⟩

theorem choice {α β : Type} [MulAction G α] [AddMonoid β] [DistribMulAction G β] (R : α → β → Prop) (inv : ∀ (g : G) a b, R a b → R (g • a) (g • b))
    (free : ∀ (g : G) a b, R a b → g • a = a → g = 1) : ∃ f : α → β, (∀ (g : G) a, f (g • a) = g • f a) ∧ ∀ a b, R a b → R a (f a) := by
  obtain ⟨γ, h⟩ := exists_reps (G := G) (α := α)
  have ex (a) : ∃ c, (∀ b, R a b → R a c) ∧ ∀ g : G, g • a = a → g • c = c := by
    by_cases k : ∃ b, R a b
    exacts [k.imp fun b k => ⟨fun _ _ => k, fun g e => by simp [free g a b k e]⟩, ⟨0, fun b r => (k ⟨b, r⟩).elim, by simp⟩]
  choose c r st using ex
  refine ⟨fun a => (γ a)⁻¹ • c (γ a • a), fun g a => ?_, fun a b k => by simpa using inv (γ a)⁻¹ _ _ (r _ _ (inv (γ a) _ _ k))⟩
  simpa [inv_smul_eq_iff, h, mul_smul] using (st (γ a • a) (γ (g • a) * g * (γ a)⁻¹) (by simp [mul_smul, h])).symm

section
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ}

structure Good (Ω : Set E) (𝒱 : Set (Set E)) (S : Set (Fin n → E)) (v : E → E) : Prop where
  ind : ∀ s ∈ S, LinearIndependent ℝ s
  mem : ∀ s ∈ S, ∀ i, s i ∈ Ω
  fine : ∀ s ∈ S, ∃ V ∈ 𝒱, ∀ i, s i ∈ V
  disj : ∀ s ∈ S, ∀ t ∈ S, (openConeOfTuple s ∩ openConeOfTuple t).Nonempty → s = t
  near : ∀ z ∈ Ω, ∃ s ∈ S, z ∈ closure (openConeOfTuple s) ∧ ∀ᶠ y in 𝓝 z, v y ∈ range s

theorem openConeOfTuple_map (e : E ≃L[ℝ] E') (s : Fin n → E) : MapsTo e (openConeOfTuple s) (openConeOfTuple (e ∘ s)) := fun _ ⟨t, h, k⟩ => ⟨t, h, by simp [k]⟩

theorem Good.pull {Ω 𝒱 Ω' 𝒱' v} {S : Set (Fin n → E')} (h : Good Ω' 𝒱' S v) (e : E ≃L[ℝ] E') (o : ∀ x, e x ∈ Ω' ↔ x ∈ Ω) (c : ∀ V' ∈ 𝒱', ∃ V ∈ 𝒱, e ⁻¹' V' ⊆ V) :
    Good Ω 𝒱 {s | e ∘ s ∈ S} (e.symm ∘ v ∘ e) where
  ind _ k := .of_comp e.toLinearMap (h.ind _ k)
  mem _ k i := (o _).1 (h.mem _ k i)
  fine _ k := let ⟨_, a, b⟩ := h.fine _ k; (c _ a).imp fun _ k => ⟨k.1, fun i => k.2 (b i)⟩
  disj s a t b := fun ⟨_, x, y⟩ => e.injective.comp_left (h.disj _ a _ b ⟨_, openConeOfTuple_map e s x, openConeOfTuple_map e t y⟩)
  near z k := by
    obtain ⟨s, a, b, c⟩ := h.near _ ((o z).2 k)
    exact ⟨e.symm ∘ s, by simpa [Function.comp_def], by simpa using map_mem_closure e.symm.continuous b (openConeOfTuple_map _ s),
      ((e.continuous.tendsto z).eventually c).mono fun _ ⟨i, k⟩ => ⟨i, congrArg e.symm k⟩⟩
end

section
variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ] {Ω : Set E} {F : Set (List E)} {s : ι → E} {t : κ → E} {x : E}

variable (F s) in
def IsConeVertexTuple : Prop := s.Injective ∧ ∃ g ∈ F, ∀ i, s i ∈ g

theorem exists_equiv (a : s.Injective) (b : t.Injective) (h : range s = range t) : ∃ e : ι ≃ κ, s = t ∘ e :=
  ⟨((Equiv.ofInjective s a).trans (Set.equivOfEq h)).trans (Equiv.ofInjective t b).symm, funext fun _ => (Equiv.apply_ofInjective_symm b ⟨_, _⟩).symm⟩

variable (hF : IsSimplicialFan Ω F)
include hF

theorem sp_get_of_mem {g} (h : g ∈ F) : IsConeVertexTuple F g.get := ⟨(hF.gens g h).2.1.injective, g, h, g.get_mem⟩

theorem sub {l g : List E} (h : l.Sublist g) (p) (m : p ++ g ∈ F) (ne : p ++ l ≠ []) : p ++ l ∈ F := by
  induction h generalizing p with
  | slnil => exact m
  | cons a h ih =>
    have := h.length_le
    have k := List.length_pos_iff.2 ne
    rw [List.length_append] at k
    exact ih p (by simpa [List.eraseIdx_append_of_length_le] using hF.face _ m (by simp; omega) p.length (by simp)) ne
  | cons_cons a h ih => simpa using ih (p ++ [a]) (by simpa) (by simp)

theorem IsConeVertexTuple.list (h : IsConeVertexTuple F s) (i : ι) : ∃ g ∈ F, ∃ e : Fin g.length ≃ ι, g.get = s ∘ e := by
  obtain ⟨inj, g, hg, m⟩ := h
  have k : g.filter (· ∈ range s) ∈ F := sub hF List.filter_sublist [] hg (List.ne_nil_of_mem (a := s i) (by simp [m]))
  refine ⟨_, k, exists_equiv (sp_get_of_mem hF k).1 inj ?_⟩
  rw [range_list_get]; aesop

theorem IsConeVertexTuple.carrier (h : IsConeVertexTuple F s) {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (e : x = ∑ i, w i • s i) (ne : x ≠ 0) :
    ∃ g, (g ∈ F ∧ x ∈ openConeOf g) ∧ range g.get = s '' {i | w i ≠ 0} := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ ne)
  obtain ⟨g, m, f, k⟩ := IsConeVertexTuple.list hF (s := fun i : {i // w i ≠ 0} => s i) ⟨h.1.comp Subtype.val_injective, h.2.imp fun _ k => ⟨k.1, fun _ => k.2 _⟩⟩
    ⟨i, left_ne_zero_of_smul hi⟩
  refine ⟨g, ⟨m, fun j => w (f j), fun j => (w0 _).lt_of_ne' (f j).2, ?_⟩, by rw [k, f.surjective.range_comp, image_eq_range]; rfl⟩
  rw [k, e]
  exact (Fintype.sum_of_injective (fun j => (f j).1) (Subtype.val_injective.comp f.injective) _ _
    (fun i n => by_contra fun z => n ⟨f.symm ⟨i, left_ne_zero_of_smul z⟩, by simp⟩) fun _ => rfl).symm

theorem IsConeVertexTuple.vertex (o : OpenCone Ω) (a : IsConeVertexTuple F s) (b : IsConeVertexTuple F t) (m : x ∈ Ω) {w : ι → ℝ} {u : κ → ℝ} (w0 : ∀ i, 0 ≤ w i) (u0 : ∀ i, 0 ≤ u i)
    (e : x = ∑ i, w i • s i) (f : x = ∑ i, u i • t i) {i} (ne : w i ≠ 0) : s i ∈ range t := by
  obtain ⟨g, a, e⟩ := a.carrier hF w0 e (ne_of_mem_of_not_mem m o.2.2.2.1)
  obtain ⟨g', b, f⟩ := b.carrier hF u0 f (ne_of_mem_of_not_mem m o.2.2.2.1)
  obtain rfl := (hF.cover x m).unique a b
  exact image_subset_range _ _ ((e.symm.trans f).subset ⟨i, ne, rfl⟩)

variable (s) in
def part (i : ι) : Set E := Fintype.linearCombination ℝ s '' {w | ∀ j, 0 ≤ w j ∧ w j ≤ w i}

theorem exists_part (m : x ∈ Ω) : ∃ g ∈ F, ∃ i, x ∈ part g.get i := by
  obtain ⟨g, ⟨h, w, w0, e⟩, -⟩ := hF.cover x m
  have := Fin.pos_iff_nonempty.1 (List.length_pos_iff.2 (hF.gens g h).1)
  exact ⟨g, h, (Finite.exists_max w).imp fun i k => ⟨w, fun j => ⟨(w0 j).le, k j⟩, e.symm⟩⟩

theorem near_part (m : x ∈ Ω) : ∃ A : Set (List E), A.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ g ∈ F, ∀ i, y ∈ part g.get i → g ∈ A ∧ x ∈ part g.get i := by
  obtain ⟨N, hN, fin⟩ := hF.locfin x m
  have cl (g) (h : g ∈ F) (i) : IsClosed (part g.get i) := by
    refine (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (hF.gens g h).2.1.fintypeLinearCombination_injective)).isClosedMap _ ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun j => (isClosed_le continuous_const (continuous_apply j)).and (isClosed_le (continuous_apply j) (continuous_apply i))
  refine ⟨_, fin, ?_⟩
  filter_upwards [hN, fin.eventually_all.2 fun g h => eventually_all.2 fun i =>
    eventually_imp_distrib_left.2 ((cl g h.1 i).isOpen_compl.eventually_mem (x := x))] with y a b g h i k
  have : g ∈ F ∧ (coneOf g ∩ N).Nonempty := ⟨h, y, k.imp fun w k => ⟨fun j => (k.1 j).1, k.2.symm⟩, a⟩
  exact ⟨this, by_contra fun n => b g this i n k⟩

variable [FiniteDimensional ℝ E] {n : ℕ} (dim : Module.finrank ℝ E = n) (o : OpenCone Ω)
include dim o

theorem exists_top (m : x ∈ Ω) : ∃ (s : Fin n → E) (i : _), IsConeVertexTuple F s ∧ x ∈ part s i := by
  obtain ⟨A, fin, ev⟩ := near_part hF m
  have de : ∀ᶠ y in residual E, ∀ g ∈ A, Submodule.span ℝ (range g.get) ≠ ⊤ → y ∉ Submodule.span ℝ (range g.get) :=
    fin.eventually_all.2 fun g _ => eventually_imp_distrib_left.2 fun ne => residual_of_dense_open (Submodule.closed_of_finiteDimensional _).isOpen_compl
      (interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 (mt (Submodule.eq_top_of_nonempty_interior' _) ne)))
  obtain ⟨y, a, b, c⟩ := (dense_of_mem_residual de).inter_nhds_nonempty (ev.and (o.1.eventually_mem m))
  obtain ⟨g, h, i, k⟩ := exists_part hF c
  have top := not_not.1 fun ne => a g (b g h i k).1 ne ((Submodule.mem_span_range_iff_exists_fun ℝ).2 (k.imp fun _ => And.right))
  obtain rfl : n = g.length := by simpa [dim] using Module.finrank_eq_card_basis (.mk (hF.gens g h).2.1 top.ge)
  exact ⟨_, i, sp_get_of_mem hF h, (b g h i k).2⟩

theorem good_of_fan (n0 : 0 < n) {act : G →* E ≃L[ℝ] E} {𝒱} (inv : ArtinGalois.TFan.Inv act F) (so : FanSubordinate F 𝒱) (pr : ProperOnRays act Ω) (tf : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∃ (S : Set (Fin n → E)) (v : _), Good Ω 𝒱 S v ∧ (∀ g, ∀ s ∈ S, act g ∘ s ∈ S) ∧ ∀ g x, v (act g x) = act g (v x) := by
  let _ : DistribMulAction G E := {
    smul g := act g, one_smul := DFunLike.congr_fun act.map_one, mul_smul a b := DFunLike.congr_fun (act.map_mul a b)
    smul_zero g := (act g).map_zero, smul_add g := (act g).map_add }
  have := Fin.pos_iff_nonempty.1 n0
  have free {A : Set E} (fin : A.Finite) (ne : A.Nonempty) (sub : A ⊆ Ω) {g : G} (e : g • A = A) : g = 1 :=
    tf g (finite_zpowers.1 ((pr.2 A sub fin.isCompact).subset fun k h => ⟨_, ne.some_mem, k • ne.some,
      Eq.subset (Subgroup.zpowers_le (H := MulAction.stabilizer G A) |>.2 e h) (smul_mem_smul_set ne.some_mem), 1, one_pos, (one_smul ℝ _).symm⟩))
  have sp {k} {s : Fin k → E} (g : G) (h : IsConeVertexTuple F s) : IsConeVertexTuple F (g • s) :=
    let ⟨i, l, a, b⟩ := h; ⟨(act g).injective.comp i, (inv.1 g l a).imp fun _ k => ⟨k.1, fun i => k.2.mem_iff.2 (List.mem_map_of_mem (b i))⟩⟩
  have mem {s : Fin n → E} (h : IsConeVertexTuple F s) (i) : s i ∈ Ω := let ⟨_, l, a, b⟩ := h; (hF.gens l a).2.2 _ (b i)
  have re {k l} {s : Fin k → E} {x i} (e : Fin l ≃ Fin k) (h : x ∈ part s i) : x ∈ part (s ∘ e) (e.symm i) :=
    let ⟨w, a, b⟩ := h; ⟨w ∘ e, fun j => by simpa using a (e j), (e.sum_comp fun i => w i • s i).trans b⟩
  obtain ⟨f, fi, hf⟩ := choice (G := G) (fun A (s : Fin n → E) => IsConeVertexTuple F s ∧ range s = A) (fun g _ s h => ⟨sp g h.1, h.2 ▸ (smul_set_range g s).symm⟩)
    (by rintro g _ s ⟨h, rfl⟩; exact free (finite_range s) (range_nonempty s) (range_subset_iff.2 (mem h)))
  obtain ⟨v, vi, hv⟩ := choice (G := G) (fun y u => y ∈ Ω ∧ ∃ (k : ℕ) (s : Fin k → E) (i : _), IsConeVertexTuple F s ∧ y ∈ part s i ∧ s i = u)
    (by
      rintro g _ _ ⟨m, k, s, i, h, ⟨w, a, rfl⟩, rfl⟩
      exact ⟨pr.1 g _ m, k, _, i, sp g h, ⟨w, a, show ∑ i, w i • act g (s i) = act g (∑ i, w i • s i) by simp⟩, rfl⟩)
    fun g y _ h e => free (finite_singleton y) (by simp) (by simpa using h.1) (by simpa)
  refine ⟨{s | IsConeVertexTuple F s ∧ f (range s) = s}, v, ⟨fun s h => ?_, fun s h => mem h.1, ?_, ?_, fun z m => ?_⟩,
    fun g s h => ⟨sp g h.1, (congrArg f (smul_set_range g s)).symm.trans ((fi g _).trans (congrArg (g • ·) h.2))⟩, vi⟩
  · obtain ⟨g, m, e, k⟩ := h.1.list hF ⟨0, n0⟩
    exact (linearIndependent_equiv' e k.symm).1 (hF.gens g m).2.1
  · rintro s ⟨h, -⟩
    obtain ⟨g, a, b⟩ := h.2
    refine (so g a).imp fun V k => ⟨k.1, fun i => k.2 ⟨?_, ne_of_mem_of_not_mem (mem h i) o.2.2.2.1⟩⟩
    obtain ⟨j, e⟩ := List.get_of_mem (b i)
    exact ⟨fun k => if k = j then 1 else 0, fun _ => by positivity, by simp [← e]⟩
  · rintro s a t b ⟨x, ⟨w, w0, e⟩, u, u0, k⟩
    have pos := Finset.sum_pos (fun i _ => w0 i) Finset.univ_nonempty
    have m := o.2.2.2.2.1 _ (o.2.1.centerMass_mem (fun i _ => (w0 i).le) pos fun i _ => mem a.1 i) _ pos
    rw [Finset.centerMass, smul_inv_smul₀ pos.ne', ← e] at m
    refine a.2.symm.trans (.trans (congrArg f (subset_antisymm ?_ ?_)) b.2) <;> rintro _ ⟨i, rfl⟩
    exacts [a.1.vertex hF o b.1 m (w0 · |>.le) (u0 · |>.le) e k (w0 i).ne', b.1.vertex hF o a.1 m (u0 · |>.le) (w0 · |>.le) k e (u0 i).ne']
  obtain ⟨s, ⟨hs, fs⟩, _, u, u0, eu⟩ : ∃ s : Fin n → E, (IsConeVertexTuple F s ∧ f (range s) = s) ∧ ∃ i, z ∈ part s i := by
    obtain ⟨s, i, a, b⟩ := exists_top hF dim o m
    obtain ⟨c, d⟩ := hf _ s ⟨a, rfl⟩
    obtain ⟨e, k⟩ := exists_equiv c.1 a.1 d
    exact ⟨_, ⟨c, congrArg f d⟩, e.symm i, k ▸ re e b⟩
  refine ⟨s, ⟨hs, fs⟩, eu ▸ map_mem_closure (s := univ.pi fun _ => Ioi 0) (LinearMap.continuous_of_finiteDimensional _) ?_ fun w h => ⟨w, (h · trivial), rfl⟩, ?_⟩
  · rw [closure_pi_set, closure_Ioi]; exact fun i _ => (u0 i).1
  filter_upwards [(near_part hF m).choose_spec.2, o.1.eventually_mem m] with y nr my
  obtain ⟨g, h, i, k⟩ := exists_part hF my
  obtain ⟨-, _, t, j, ht, k, ev⟩ := hv y _ ⟨my, _, _, i, sp_get_of_mem hF h, k, rfl⟩
  obtain ⟨g, h, e, eg⟩ := ht.list hF j
  obtain ⟨-, w, w0, ew⟩ := nr g h (e.symm j) (eg ▸ re e k)
  have := (sp_get_of_mem hF h).vertex hF o hs m (w0 · |>.1) (u0 · |>.1) ew.symm eu.symm (i := e.symm j) fun z => o.2.2.2.1 (by
    rwa [← ew, show w = 0 from funext fun i => ((w0 i).2.trans z.le).antisymm (w0 i).1, map_zero] at m)
  rwa [eg, Function.comp_apply, e.apply_symm_apply, ev] at this
end

theorem exists_good (fan : FanExP) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n} (n0 : 0 < n) (dim : Module.finrank ℝ E = n)
    {Ω 𝒱} {act : G →* E ≃L[ℝ] E} (o : IsOpenPointedConvexCone Ω) (pr : RaysProper act Ω) (ad : ArtinGalois.OpenConeFanExistence.Adm act Ω 𝒱) (tf : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∃ (S : Set (Fin n → E)) (v : _), Good Ω 𝒱 S v ∧ (∀ g, ∀ s ∈ S, act g ∘ s ∈ S) ∧ ∀ g x, v (act g x) = act g (v x) := by
  obtain ⟨E', _, _, _, ⟨e⟩⟩ : ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℝ E'), FiniteDimensional ℝ E' ∧ Nonempty (E' ≃L[ℝ] E) :=
    ⟨EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), inferInstance, inferInstance, inferInstance, ⟨toEuclidean.symm⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : G →* E' ≃L[ℝ] E', ∀ g x, a g x = e.symm (act g (e x)) :=
    ⟨.mk' (fun g => (e.trans (act g)).trans e.symm) fun g h => DFunLike.ext _ _ fun x => by
      rw [map_mul]; exact congrArg (fun x => e.symm (act g x)) (e.apply_symm_apply _).symm, fun _ _ => rfl⟩
  obtain ⟨op, cv, ne, z, sm, pt⟩ := o
  have o : OpenCone (e ⁻¹' Ω) := ⟨op.preimage e.continuous, cv.linear_preimage e.toLinearMap, ne.preimage e.surjective, by simpa,
    fun x => by simpa using sm (e x), fun x => by simpa [← e.preimage_closure] using pt (e x)⟩
  have pr' : ProperOnRays a (e ⁻¹' Ω) := ⟨fun g x => by simpa [ha] using pr.1 g (e x), fun K s c =>
    (pr.2 _ (image_subset_iff.2 s) (c.image e.continuous)).subset fun g ⟨x, hx, y, hy, t, t0, k⟩ =>
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, t, t0, by simpa [ha] using congrArg e k⟩⟩
  obtain ⟨F, hF, inv, so⟩ := fan E' _ G a (preimage e '' 𝒱) o pr' ⟨forall_mem_image.2 fun V h =>
    ⟨(ad.1 V h).1.preimage e.continuous, preimage_mono (ad.1 V h).2.1, fun x => by simpa using (ad.1 V h).2.2 (e x)⟩,
    fun g => forall_mem_image.2 fun V h => ⟨_, ad.2.1 g V h, by simp only [← e.image_symm_eq_preimage, image_image, ha, e.apply_symm_apply]⟩,
    fun x m => let ⟨V, h, k⟩ := ad.2.2 m; ⟨_, ⟨V, h, rfl⟩, k⟩⟩
  obtain ⟨S, v, gd, iS, iv⟩ := good_of_fan hF (e.toLinearEquiv.finrank_eq.trans dim) o n0 inv so pr' tf
  exact ⟨_, _, gd.pull e.symm (by simp) (forall_mem_image.2 fun V h => ⟨V, h, fun _ => by simp⟩),
    fun g s h => by simpa [Function.comp_def, ha] using iS g _ h, fun g x => by simpa [ha] using congrArg e (iv g (e.symm x))⟩

end ArtinSoluble.L.FE.SimplicialFanComponent
