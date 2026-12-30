import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.AlexanderSpanier
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.Tr
open SoftComplexes (meq)
open SubquotientSheaf
variable {X Y W G : Type} [AddCommGroup W] [TopologicalSpace X] [TopologicalSpace Y] [T3Space X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X] [DistribMulAction G W] {F : SubquotientSheaf X W} {f : C(X, Y)}
  {a b : AlexanderSpanierCochain X W} {k : ℤ} {x : X} {S : Set X} {p : ℕ}

def act (σ : G) : AlexanderSpanierCochain X W →+ AlexanderSpanierCochain X W := pull (σ⁻¹ • ·) (DistribSMul.toAddMonoidHom W σ)
@[simp] theorem act_one : act (1 : G) a = a := by ext; simp [act]
@[simp] theorem act_act (σ τ : G) : act σ (act τ a) = act (σ * τ) a := by ext; simp [act, mul_smul, Function.comp_def]

variable (G F f p)
structure Acts : Prop where
  inv : ∀ (σ : G) x, f (σ • x) = f x
  reg : ∀ (σ : G) x, ∀ w ∈ F.reg x, σ • w ∈ F.reg (σ • x)
  null : ∀ (σ : G) x, ∀ w ∈ F.null x, σ • w ∈ F.null (σ • x)
  cont : ∀ x, ∀ w ∈ F.reg x, ∀ᶠ q : G × X in 𝓝 (1, x), q.1 • w - w ∈ F.null q.2

def Good (S : Set X) : Prop := Flat f S ∧ ∀ (σ : G) x, σ • x ∈ S ↔ x ∈ S
def Tubes : Prop := ∀ (x : X) O, IsOpen O → (∀ σ : G, σ • x ∈ O) → ∃ S ∈ 𝓝 x, IsCompact S ∧ S ⊆ O ∧ Good G f S

def Parts : Prop := ∀ x, ∀ V ∈ 𝓝 (1 : G), ∀ t : Set W, t.Finite → ∃ (I : Type) (_ : Fintype I) (g : I → G) (E : I → W →+ W),
  (∀ i, ∀ w ∈ F.reg x, E i w ∈ F.reg x) ∧ (∀ i, ∀ w ∈ F.null x, E i w ∈ F.null x) ∧ (∀ w ∈ t, w ∈ F.reg x → ∑ i, E i w - p • w ∈ F.null x) ∧
  ∀ σ : G, σ • x = x → ∃ π : I ≃ I, ∀ i, (σ * g i)⁻¹ * g (π i) ∈ V ∧ ∀ w ∈ t, w ∈ F.reg x → σ • E i w - E (π i) (σ • w) ∈ F.null x

def SubquotientSheaf.M (k : ℤ) : AddSubgroup (AlexanderSpanierCochain X W) := F.C k ⊓ (⨅ x, F.B f k x).copy {a | ∀ x, a ∈ F.B f k x} (by ext; simp)
variable {G F f p}

theorem Good.op {T} (h : Good G f S) (k : Good G f T) (o : Prop → Prop → Prop) : Good G f {x | o (x ∈ S) (x ∈ T)} :=
  ⟨h.1.op k.1 o, by simp [h.2, k.2]⟩

theorem ev_range {T A Z : Type} {u : T → A} {l : Filter Z} (h : (range u).Finite) (P : A → Z → Prop) (k : ∀ t, ∀ᶠ z in l, P (u t) z) :
    ∀ᶠ z in l, ∀ t, P (u t) z := ((h.eventually_all (p := P)).2 (forall_mem_range.2 k)).mono fun _ => forall_mem_range.1

namespace Acts
variable (h : Acts G F f)
include h

theorem N (σ : G) : act σ a ∈ F.N (σ • x) ↔ a ∈ F.N x :=
  have (σ : G) {a x} (n : a ∈ F.N x) : act σ a ∈ F.N (σ • x) := loc_pull ((continuous_const_smul _).tendsto' _ _ (inv_smul_smul σ x)) n (h.null σ x)
  ⟨fun n => by simpa using this σ⁻¹ n, this σ⟩

theorem act_pull {W' : Type} [AddCommGroup W'] (σ : G) (g : W' →+ W) (β s) : act σ (pull f g β) s = σ • pull f g β s := by
  simp [act, Function.comp_def, h.inv]

theorem B (σ : G) : act σ a ∈ F.B f k (σ • x) ↔ a ∈ F.B f k x :=
  have (σ : G) {a x} (n : a ∈ F.B f k x) : act σ a ∈ F.B f k (σ • x) := let ⟨β, g, r, n⟩ := mem_B.1 n
    mem_B.2 ⟨pull id (DistribSMul.toAddMonoidHom W σ) β, deg_pull g, loc_pull (continuous_id.tendsto' _ _ (h.inv σ x)) r (h.reg σ x),
      meq ((h.N σ).2 n) (by ext; simp [h.act_pull])⟩
  ⟨fun n => by simpa using this σ⁻¹ n, this σ⟩

theorem N' (σ : G) (n : a ∈ F.N (σ⁻¹ • x)) : act σ a ∈ F.N x := by simpa using (h.N σ).2 n

theorem M (σ : G) (m : a ∈ F.M f k) : act σ a ∈ F.M f k :=
  have (x : X) : act σ a ∈ F.B f k x := by simpa using (h.B σ).2 (m.2 (σ⁻¹ • x))
  let ⟨_, _, c, n⟩ := m.1.3
  ⟨⟨deg_pull m.1.1, fun x _ => B_le (this x), _, subset_univ _, c.image (continuous_const_smul σ),
    fun x k => h.N' σ (n _ ⟨trivial, fun m => k.2 ⟨_, m, by simp⟩⟩)⟩, this⟩

theorem smooth (dg : a ∈ deg k) (m : a ∈ F.B f k x) : ∀ᶠ q : G × X in 𝓝 (1, x), act q.1 a - a ∈ F.N q.2 := by
  obtain ⟨β, g, r, n⟩ := mem_B.1 m
  replace n := F.ev_N (sub_mem dg (deg_pull g)) n
  filter_upwards [n.prod_inr_nhds 1, ((continuous_fst.inv.smul continuous_snd).tendsto' ((1 : G), x) x (by simp)).eventually n,
    loc_ev (N := fun q : G × X => (F.null q.2).comap (DistribSMul.toAddMonoidHom W q.1 - AddMonoidHom.id W)) g r
      (f.continuous.snd'.tendsto (1, x)) (h.cont x)] with q a b c
  exact meq (add_mem (sub_mem (h.N' q.1 b) a) (loc_pull (f.continuous.tendsto _) c fun _ => AddSubgroup.mem_comap.1)) (by ext; simp [h.act_pull]; abel)

variable [CompactSpace G] (tb : Tubes G f)
include tb

theorem spread {u : List G → AlexanderSpanierCochain X W} (fin : (range u).Finite) (dg : ∀ l, u l ∈ deg k) (bs : ∀ l, u l ∈ F.B f k x)
    (lc : ∀ σ : G, ∀ᶠ τ in 𝓝 σ, ∀ l : List G, u (l.map (τ * ·)) = u (l.map (σ * ·)))
    (eq : ∀ σ : G, σ • x = x → ∀ l, act σ (u l) - u (l.map (σ * ·)) ∈ F.N x) {U : X → Prop} (hU : ∀ᶠ z in 𝓝 x, U z) :
    ∃ S ∈ 𝓝 x, IsCompact S ∧ Good G f S ∧ ∃ v : List G → AlexanderSpanierCochain X W, (∀ l, v l ∈ deg k) ∧
      (∀ (σ : G) (l : List G), ∀ z ∈ S, v (l.map (σ * ·)) - act σ (v l) ∈ F.N z) ∧
      ∀ z ∈ S, ∃ σ : G, U (σ • z) ∧ ∀ l, act σ (v l) - u (l.map (σ * ·)) ∈ F.N (σ • z) := by
  have : ∀ᶠ q : X × X in 𝓝 (x, x), ∀ σ ∈ (univ : Set G), σ • q.1 = q.2 → ∀ l, act σ (u l) - u (l.map (σ * ·)) ∈ F.N q.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun σ _ => ?_
    by_cases e : σ • x = x
    · have a := ev_range fin (fun a (q : G × X) => act q.1 (act σ a) - act σ a ∈ F.N q.2) fun l => h.smooth (deg_pull (dg l)) ((h.B σ).2 (bs l))
      have b := ev_range (u := fun l => act σ (u l) - u (l.map (σ * ·))) ((fin.image2 (act σ · - ·) fin).subset
        (range_subset_iff.2 fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)) (· ∈ F.N ·) fun l => F.ev_N (sub_mem (deg_pull (dg l)) (dg _)) (eq σ e l)
      filter_upwards [(Continuous.tendsto' (f := fun q : (X × X) × G => (q.2 * σ⁻¹, q.1.2)) (by fun_prop) ((x, x), σ) _ (by simp [e])).eventually a,
        (b.prod_inr_nhds x).prod_nhds (lc σ)] with q a b _ l
      exact meq (add_mem (a l) (b.1 l)) (by simp [b.2])
    · exact ((isOpen_ne_fun (continuous_snd.smul continuous_fst.fst) continuous_fst.snd).eventually_mem (x := ((x, x), σ)) e).mono fun _ n e => (n e).elim
  rw [nhds_prod_eq, eventually_prod_self_iff'] at this
  obtain ⟨t, ht, H⟩ := this
  obtain ⟨O, le, o, xO⟩ := mem_nhds_iff.1 (inter_mem ht hU)
  obtain ⟨S, n, c, sub, gd⟩ := tb x (⋃ σ : G, (σ • ·) ⁻¹' O) (isOpen_iUnion fun _ => o.preimage (by fun_prop)) fun σ => mem_iUnion.2 ⟨σ⁻¹, by simpa⟩
  replace sub z (m : z ∈ S) : ∃ σ : G, σ • z ∈ O := mem_iUnion.1 (sub m)
  choose v dv hv using fun l : List G => F.glue (k := k) c (P := fun z a => ∀ σ : G, σ • z ∈ O → act σ a - u (l.map (σ * ·)) ∈ F.N (σ • z))
    (fun z m a b ha => ⟨fun hb => let ⟨σ, m⟩ := sub z m; (h.N σ).1 (meq (sub_mem (ha σ m) (hb σ m))), fun n σ m => meq (sub_mem (ha σ m) ((h.N σ).2 n))⟩)
    fun z m => let ⟨τ, m⟩ := sub z m
      ⟨act τ⁻¹ (u (l.map (τ * ·))), deg_pull (dg _), ((o.preimage (continuous_const_smul τ)).eventually_mem m).mono fun y a σ b =>
        meq (H _ (le a).1 _ (le b).1 (σ * τ⁻¹) trivial (by simp [mul_smul]) (l.map (τ * ·))) (by simp)⟩
  refine ⟨S, n, c, gd, v, dv, fun τ l z m => ?_, fun z m => (sub z m).imp fun σ k => ⟨(le k).2, fun l => hv l z m σ k⟩⟩
  obtain ⟨σ, k⟩ := sub z m
  have := hv l _ ((gd.2 τ⁻¹ z).2 m) (σ * τ)
  rw [mul_smul, smul_inv_smul] at this
  exact (h.N σ).1 (meq (sub_mem (hv (l.map (τ * ·)) z m σ k) (this k)) (by simp))

variable [TotallyDisconnectedSpace G] (pt : Parts G F p)
include pt

theorem acyc {Q : Type} [AddCommGroup Q] [DistribMulAction G Q] {q : AlexanderSpanierCochain X W →+ Q} (qe : ∀ a b, q a = q b ↔ ∀ x, a - b ∈ F.N x)
    (qa : ∀ (σ : G) a, q (act σ a) = σ • q a) (n c) (hc : c ∈ homog G ((F.M f k).map q) (n + 1)) (z : δ c = 0) :
    ∃ e ∈ homog G ((F.M f k).map q) n, δ e = p • c := by
  classical
  have (w) (m : w ∈ (F.M f k).map q) : ∃ a ∈ F.M f k, q a = w ∧ (w = 0 → a = 0) :=
    if e : w = 0 then ⟨0, by simp [e]⟩ else by simpa [e] using m
  choose! s sM sq s0 using this
  obtain ⟨N, c', fac⟩ := homog_level hc
  obtain ⟨A, AM, Aq, A0, AN, fin⟩ : ∃ A : List G → AlexanderSpanierCochain X W, (∀ l, A l ∈ F.M f k) ∧ (∀ l, q (A l) = c l) ∧ (∀ l, l.length ≠ n + 1 → A l = 0) ∧
      (∀ l m : List G, l.map (QuotientGroup.mk (s := N.toSubgroup)) = m.map QuotientGroup.mk → A l = A m) ∧ (range A).Finite :=
    ⟨s ∘ c, fun l => sM _ (hc.1 l), fun l => sq _ (hc.1 l), fun l e => s0 _ (hc.1 l) (hc.2.1 l e), fun l m e => congrArg s (by rw [fac, e, fac]),
      range_comp s c ▸ (finite_range_of_mem_homog hc).image s⟩
  have Aσ (σ : G) (l : List G) := (qe (A (l.map (σ * ·))) (act σ (A l))).1 (by rw [qa, Aq, Aq, hc.2.2.1])
  have Aδ l := (qe (δ A l) 0).1 (by rw [← δ_hom, funext Aq, z, map_zero]; rfl)
  let P (S : Set X) := ∀ T ⊆ S, Good G f T → ∃ e ∈ homog G ((F.M f k).map q) n, ∀ l, l.length = n + 1 → δ e l = q (cut T (p • A l))
  have key x : ∃ S ∈ 𝓝 x, Good G f S ∧ P S := by
    obtain ⟨I, _, g, E, Er, En, sum, eqv⟩ := pt x _ N.mem_nhds_one (⋃ a ∈ range A, range a)
      (fin.biUnion (forall_mem_range.2 fun l => let ⟨_, f, m⟩ := (AM l).1.1.1; f.subset (range_subset_iff.2 m)))
    have vs l s : A l s ∈ ⋃ a ∈ range A, range a := mem_iUnion₂.2 ⟨_, ⟨l, rfl⟩, s, rfl⟩
    have EN i {a} (n : a ∈ F.N x) : pull id (E i) a ∈ F.N x := loc_pull tendsto_id n (En i)
    let u l := ∑ i, pull id (E i) (A (g i :: l))
    have fu : (range u).Finite := ((Finite.pi' fun _ : I => fin).image fun a => ∑ i, pull id (E i) (a i)).subset
      (range_subset_iff.2 fun l => ⟨fun i => A (g i :: l), fun _ => ⟨_, rfl⟩, rfl⟩)
    have du l : u l ∈ deg k := sum_mem fun _ _ => deg_pull (AM _).1.1
    have bu l : u l ∈ F.B f k x := sum_mem fun i _ => let ⟨β, g, r, n⟩ := mem_B.1 ((AM (g i :: l)).2 x)
      mem_B.2 ⟨pull id (E i) β, deg_pull g, loc_pull tendsto_id r (Er i), meq (EN i n) (by ext; simp)⟩
    have uN (μ ν : G → G) (e : ∀ g, (μ g : G ⧸ N.toSubgroup) = ν g) (l : List G) : u (l.map μ) = u (l.map ν) :=
      Fintype.sum_congr _ _ fun i => congrArg _ (AN _ _ (by simp [e]))
    have δu l : δ u l - p • A l ∈ F.N x := by
      have : ∑ i, pull id (E i) (A l) - p • A l ∈ F.N x := Eventually.mono ((AM l).1.2 x trivial) fun s r => by simpa using sum _ (vs l s) r
      refine meq (sub_mem this (sum_mem (t := .univ) fun i _ => EN i (Aδ (g i :: l) x))) ?_
      rw [show u = _ from (Finset.sum_fn _ _).symm, map_sum, Finset.sum_apply]
      simp only [δ_hom, δ_cons, sub_zero, map_sub, Finset.sum_sub_distrib]; abel
    obtain ⟨t, ft, ht⟩ := exists_finite_coboundary_values (X := G) fu (n + 1)
    obtain ⟨S, nS, cS, gd, v, dv, ev, hv⟩ := h.spread tb fu du bu
      (fun σ => (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := N.toSubgroup))).eventually_eq σ).mono
        fun τ e => uN _ _ (by simp [e])) (fun σ e l => by
        obtain ⟨π, hπ⟩ := eqv σ e
        rw [map_sum, show u (l.map (σ * ·)) = _ from (Equiv.sum_comp π _).symm, ← Finset.sum_sub_distrib]
        refine sum_mem fun i _ => ?_
        rw [AN (g (π i) :: _) ((g i :: l).map (σ * ·)) (congrArg₂ List.cons (QuotientGroup.eq.2 (hπ i).1).symm rfl)]
        have : act σ (pull id (E i) (A (g i :: l))) - pull id (E (π i)) (act σ (A (g i :: l))) ∈ F.N x :=
          Eventually.mono (loc_pull (g := .id W) ((continuous_const_smul σ⁻¹).tendsto' x x (inv_smul_eq_iff.2 e.symm))
            ((AM (g i :: l)).1.2 x trivial) fun _ => id) fun s r => by simpa [act] using (hπ i).2 _ (vs _ _) r
        exact meq (sub_mem this (EN (π i) (Aσ σ (g i :: l) x))))
      ((ev_range fu (· ∈ F.B f k ·) fun l => (B_open (du l)).mem_nhds (bu l)).and
        (ev_range (u := fun l : {l : List G // l.length = n + 1} => δ u l - p • A l) ((ft.image2 (· - p • ·) fin).subset
          (range_subset_iff.2 fun l => ⟨_, ht u mem_range_self l l.2, _, ⟨l, rfl⟩, rfl⟩)) (· ∈ F.N ·)
          fun l => F.ev_N (sub_mem (δ_mem _ fun l _ _ => du l) (nsmul_mem (AM l).1.1 p)) (δu l)))
    refine ⟨S, nS, gd, fun T le gT => ?_⟩
    choose! σ hU hv using hv
    have out {z a} (n : z ∉ S) : cut T a ∈ F.N z := cut_out fun m => n (closure_minimal le cS.isClosed m)
    have ce a b (e : ∀ z ∈ S, a - b ∈ F.N z) : q (cut T a) = q (cut T b) := (qe _ _).2 fun z => by
      rw [← map_sub]; exact if m : z ∈ S then loc_cut (e z m) else out m
    refine ⟨fun l => q (cut T (v l)), ⟨fun l => ⟨_, ?_, rfl⟩, fun l e => ?_, fun τ l => ?_, _, N.mem_nhds_one, fun ν hν l => ?_⟩, fun l e => ?_⟩
    · have (z : X) : cut T (v l) ∈ F.B f k z :=
        if m : z ∈ S then B_cut gT.1 ((h.B (σ z)).1 (meq (add_mem (B_null (hv z m l)) ((hU z m).1 _)) (sub_add_cancel ..))) else B_null (out m)
      exact ⟨⟨deg_cut (dv l), fun z _ => B_le (this z), S, subset_univ _, cS, fun _ m => out m.2⟩, this⟩
    · refine (ce _ 0 fun z m => (h.N (σ z)).1 (meq (hv z m l) ?_)).trans (by simp)
      simp [u, A0, e]
    · exact (ce _ _ (ev τ l)).trans ((congrArg q (by ext; simp [act, gT.2])).trans (qa τ _))
    · refine ce _ _ fun z m => (h.N (σ z)).1 (meq (sub_mem (hv z m (l.map ν)) (hv z m l)) ?_)
      rw [List.map_map, uN ((σ z * ·) ∘ ν) (σ z * ·) fun g => congrArg ((σ z : G ⧸ N.toSubgroup) * ·) (QuotientGroup.eq.2 (hν g)).symm]; simp
    · rw [δ_hom, δ_hom]
      refine ce _ _ fun z m => (h.N (σ z)).1 (meq (add_mem (add_mem (δ_mem _ (l := l) (c := (fun l => act (σ z) (v l)) - fun l => u (l.map (σ z * ·)))
        fun l _ _ => hv z m l) ((hU z m).2 ⟨l.map (σ z * ·), by simpa⟩)) (nsmul_mem (Aσ (σ z) l _) p)) ?_)
      simp only [map_sub, Pi.sub_apply, δ_hom, δ_map, map_nsmul, smul_sub]; abel
  obtain ⟨S, le, gd, H⟩ := (fin.isCompact_biUnion (f := fun a => {x ∈ univ | a ∉ F.N x}) (forall_mem_range.2 fun l => SoftComplexes.supp F.soft (AM l).1)).induction_on
    (p := fun K => ∃ S, K ⊆ interior S ∧ Good G f S ∧ P S)
    ⟨∅, by simp, ⟨fun _ => ⟨∅, by simp⟩, by simp⟩, fun T le _ => ⟨0, zero_mem _, by simp [show cut (W := W) T = 0 by ext; simp [subset_empty_iff.1 le]]⟩⟩
    (fun _ _ l ⟨S, a, b⟩ => ⟨S, l.trans a, b⟩) (fun _ _ ⟨S, a, b, c⟩ ⟨S', a', b', c'⟩ =>
      ⟨S ∪ S', (union_subset_union a a').trans subset_interior_union, b.op b' Or, fun T le gT => by
        obtain ⟨e, m, he⟩ := c (T ∩ S) inter_subset_right (gT.op b And)
        obtain ⟨e', m', he'⟩ := c' (T \ S) (diff_subset_iff.2 le) (gT.op b (· ∧ ¬ ·))
        refine ⟨_, add_mem m m', fun l k => ?_⟩
        rw [map_add, Pi.add_apply, he l k, he' l k, ← map_add]; congr 1; ext s; by_cases h : s.1 ∈ S <;> simp [h]⟩)
    fun x _ => let ⟨S, n, h⟩ := key x; ⟨_, nhdsWithin_le_nhds (interior_mem_nhds.2 n), S, subset_rfl, h⟩
  obtain ⟨e, m, he⟩ := H S subset_rfl gd
  refine ⟨e, m, funext fun l => ?_⟩
  by_cases k : l.length = n + 1
  · rw [he l k, map_nsmul, map_nsmul, ← (qe (A l) (cut S (A l))).2 fun x =>
      if n : A l ∈ F.N x then sub_mem n (loc_cut n) else cut_in _ (mem_interior_iff_mem_nhds.1 (le (mem_iUnion₂.2 ⟨_, ⟨l, rfl⟩, trivial, n⟩))), Aq]; rfl
  · simp [(homog_δ m).2.1 l k, hc.2.1 l k]

theorem primitive [LocallyCompactSpace X] (light : ∀ x, ∀ U ∈ 𝓝 x, ∃ S ∈ 𝓝 x, closure S ⊆ U ∧ Flat f S) {k : ℕ}
    (deep : ∀ j < (k : ℤ), F.cx.Vanishes univ j) (ex : F.cx.Exact univ k a) (bs : ∀ x, a ∈ F.B f k x) (inv : ∀ (σ : G) x, act σ a - a ∈ F.N x) :
    ∃ b ∈ F.M f (k - 1), (∀ (σ : G) x, act σ b - b ∈ F.N x) ∧ ∀ x, d b - p ^ k • a ∈ F.N x := by
  let N := (⨅ x, F.N x).copy {a | ∀ x, a ∈ F.N x} (by ext; simp)
  let q := QuotientAddGroup.mk' N
  let _ : DistribMulAction G (AlexanderSpanierCochain X W ⧸ N) :=
    { smul σ := QuotientAddGroup.map N N (act σ) fun _ n _ => h.N' σ (n _)
      one_smul := QuotientAddGroup.forall_mk.2 fun _ => congrArg q act_one
      mul_smul σ τ := QuotientAddGroup.forall_mk.2 fun _ => congrArg q (act_act σ τ).symm
      smul_zero _ := AddMonoidHom.map_zero _
      smul_add _ := AddMonoidHom.map_add _ }
  let D := QuotientAddGroup.map N N d fun _ n x => loc_d (n x)
  have qe a b : q a = q b ↔ ∀ x, a - b ∈ F.N x := QuotientAddGroup.eq_iff_sub_mem
  have key {j a} (ex : F.cx.Exact univ j a) (bs : ∀ x, a ∈ F.B f j x) : q a ∈ ((F.M f (j - 1)).map q).map D := by
    obtain ⟨b, m, e⟩ := ex.2
    obtain ⟨c, mc, hc⟩ := exists_basic light isClosed_univ m fun x m => by
      rw [sub_add_cancel]; exact meq (sub_mem (bs x) (B_null (e x m)))
    exact ⟨_, ⟨b - d c, ⟨SoftComplexes.chain_sub m (SoftComplexes.closed_d F.soft mc).1, (hc · trivial)⟩, rfl⟩, ((qe a (d (b - d c))).2 fun x => meq (e x trivial) (by simp)).symm⟩
  obtain ⟨_, ⟨b, m, rfl⟩, i, e⟩ := serre (G := G) (d := D) (M := fun j => (F.M f (j - 1)).map q) (p := p) (k := k)
    (fun σ => QuotientAddGroup.forall_mk.2 fun a => congrArg q (d_pull _ _ a)) (by rintro j σ _ ⟨a, m, rfl⟩; exact ⟨_, h.M σ m, rfl⟩) (by
      rintro j _ ⟨a, m, rfl⟩
      filter_upwards [(((isCompact_univ (X := G)).prod (SoftComplexes.supp F.soft m.1)).image continuous_smul).eventually_forall_of_forall_eventually
        (P := fun (σ : G) x => act σ a - a ∈ F.N x) fun x _ => h.smooth m.1.1 (m.2 x)] with σ k
      refine (qe (act σ a) a).2 fun x => by_contra fun n => n ?_
      have (τ : G) : act τ a ∈ F.N x := h.N' τ (by_contra fun m => n (k x ⟨(τ, τ⁻¹ • x), ⟨trivial, trivial, m⟩, by simp⟩))
      exact meq (sub_mem (this σ) (this 1)) (by simp))
    (QuotientAddGroup.forall_mk.2 fun a => congrArg q (d_d a)) (by
      rintro j _ ⟨a, m, rfl⟩
      exact ⟨d a, by simpa using show d a ∈ F.M f _ from ⟨SoftComplexes.chain_d F.soft m.1, fun x => B_d (m.2 x)⟩, rfl⟩)
    (eq_bot_iff.2 (by rintro _ ⟨a, m, rfl⟩; exact congrArg q (deg_neg m.1.1 (by simp)))) (fun _ => h.acyc tb pt qe fun _ _ => rfl) (by
      rintro j l _ ⟨a, m, rfl⟩ z
      replace m : a ∈ F.M f j := by simpa using m
      exact key (deep j (by omega) a ⟨m.1, fun x _ => meq ((qe (d a) 0).1 z x)⟩) m.2) (key ex bs) fun σ => (qe _ _).2 (inv σ)
  exact ⟨b, m, fun σ => (qe _ _).1 (i σ), (qe _ _).1 e⟩

end Acts
end ArtinSoluble.L.BerkovichSpaces.Tr
