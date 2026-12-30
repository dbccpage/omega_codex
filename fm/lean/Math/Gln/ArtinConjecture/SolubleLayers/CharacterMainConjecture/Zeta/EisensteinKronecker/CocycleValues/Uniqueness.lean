import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Cocycle
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Staircase
noncomputable section
open Matrix Filter Topology NumberField
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {y : n → k} {φ : (n → k) → ℂ} {Γ : Type} [CommGroup Γ]
local notation "𝐞" => Z.K.emb X.Φ
open CechFormalProperties

variable (X N y) in
def globalRationalCochains := EisensteinKronecker.cochains X N fun s => rat (sec X N y s)

variable (X N y) in
def localRationalCochains := EisensteinKronecker.cochains X N fun s => rat (stalk X N y s)

variable {c : Cx X n N} {S : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))}

theorem globalRationalCochains_exact (o : Fin d ≃ n × X.Φ) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) (hr : r < d) (hc : c ∈ globalRationalCochains X N y (r + 1)) (z : dC c = 0)
    (h : r + 1 = d → HasPoles o c 0) : ∃ b ∈ globalRationalCochains X N y r, dC b = c := by
  by_cases e : r + 1 = d
  · obtain ⟨f, rfl, S₀, h₀, pl⟩ := h e
    exact CechLocalCohomology.exists_dC_eq_of_chart_exactness h₀ hc z fun S hS le ch m z => CechLocalCohomology.bd_rat o hS ch y0 y1 hr m z fun _ x => (pole_of (pl x) le).poleAt fun U h => ok_of_isChart (ch U h)
  · induction c using Germ.inductionOn
    exact CechLocalCohomology.exists_dC_eq_of_chart_exactness univ_mem hc z fun S hS _ ch m z => CechLocalCohomology.bd_rat o hS ch y0 y1 hr m z fun h => (e h).elim

theorem localRationalCochains_exact (o : Fin d ≃ n × X.Φ) (hr : r + 1 < d) (hc : c ∈ localRationalCochains X N y (r + 1)) (z : dC c = 0) : ∃ b ∈ localRationalCochains X N y r, dC b = c :=
  CechLocalCohomology.loc_rat_exact o hr hc z

theorem nil_eq [Nonempty n] {c'} (h : dC c = dC c') : atNil c = atNil c' := by
  obtain ⟨S, hS, e⟩ := CechLocalCohomology.ev_far.1 (Germ.coe_eq.1 h)
  obtain ⟨U, hU⟩ := Filter.nonempty_of_mem hS
  exact sub_left_injective (b := 0) (e [U] (List.forall_mem_singleton.2 hU))

theorem rat_le : rat (EisensteinKronecker.cochains X N S r) ≤ EisensteinKronecker.cochains X N (fun s => rat (S s)) r := fun c => c.inductionOn fun f ⟨m, m0, g, hg, e⟩ =>
  coe_mem _ ((Germ.coe_eq.1 e).mono fun s (e : g s = m • f s) => by
    have : m • f s ∈ if s.length = r then S s else ⊥ := e ▸ hg s trivial
    split_ifs at this ⊢
    · exact ⟨m, m0, this⟩
    · exact (smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul ℂ m (f s)).trans this)).resolve_left (by simpa))

theorem nil_mem : c ∈ EisensteinKronecker.cochains X N S 0 → atNil c ∈ S [] := by
  rintro ⟨f, h, rfl⟩; rw [Germ.coe_coeAddHom, atNil_coe]; exact h [] trivial

theorem exists_analyticAt_eq_atNil (h : c ∈ localRationalCochains X N y 0) : ∃ G, AnalyticAt ℂ G 0 ∧ Germ.ofFun G = atNil c := by
  obtain ⟨a, a0, h⟩ := nil_mem h
  obtain ⟨U, hU, one, h⟩ := (mem_stalk (by simp)).1 h
  have ch := List.forall_mem_singleton.2 hU
  obtain ⟨b, m, θ, t, e⟩ := (mem_rat ch).1 ⟨a, a0, h⟩
  exact ⟨_, (analyticAt_const (v := b)).mul ((t.1 0).div (((theta_den ch).1 0).pow m)
    (pow_ne_zero m fun e => by simp [den] at e; simp [e] at one)), e.symm⟩

theorem stair_unique (o : Fin (r + 1) ≃ n × X.Φ) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) {γ : Tor r →* GL n k} (hγ : ∀ g, γ g ∈ sym X N y φ) {e e'}
    (s : IsKoszulStaircase dC (fun i b => act (γ (gen i)) b - b) (globalRationalCochains X N y) (localRationalCochains X N y) (.finRange r) e) (h : HasPoles o (dC (e [])) φ)
    (s' : IsKoszulStaircase dC (fun i b => act (γ (gen i)) b - b) (globalRationalCochains X N y) (localRationalCochains X N y) (.finRange r) e') (h' : HasPoles o (dC (e' [])) φ)
    (ε : Fn (n × X.Φ) →+ ℂ) (inv : ∀ g G, AnalyticAt ℂ G 0 → ε (Fn.pull (X.gl (γ g)) (.ofFun G)) = ε (.ofFun G)) :
    ε (atNil (e (.finRange r))) = ε (atNil (e' (.finRange r))) := by
  have : Nonempty n := ⟨(o 0).1⟩
  let D : Cx X n N →+ Cx X n N := .mk' dC fun _ _ => cechDifferential_add
  let A (g) : Cx X n N →+ Cx X n N := .mk' (act (γ g)) fun _ _ => act_add (hγ g).1
  let E : Cx X n N →+ ℂ := ε.comp (.mk' atNil fun _ _ => atNil_add)
  have AA (a b v) : A a (A b v) = A (b * a) v := (act_mul (hγ b).1 (hγ a).1).symm.trans (by rw [← map_mul]; rfl)
  have st := stair_sub (d := D) (T := fun i => A (gen i) - AddMonoidHom.id (Cx X n N)) s s'
  obtain ⟨f, hf, a, ha, q⟩ := stair_end st (fun _ => cechDifferential_cechDifferential)
    (fun a b v => by simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, (A _).map_sub, AA, mul_comm]; abel)
    (fun a v => (map_sub D _ _).trans (congrArg (· - D v) (cechDifferential_act (hγ _).1)))
    (fun j g v h => sub_mem (act_mem (hγ _).1 h fun s => rat_map _ (sec_pull (hγ _).1 (hγ _).2.1 s)) h)
    (fun j g v h => sub_mem (act_mem (hγ _).1 h fun s => rat_map _ (stalk_pull (hγ _).1 (hγ _).2.1 s)) h)
    (by
      rintro j _ ⟨f, h, rfl⟩
      refine coe_mem f (far_chart.mono fun s hs => ?_)
      have := h s trivial; beta_reduce at this
      split_ifs at this ⊢; exacts [rat_map (.id _) (sec_le_stalk hs) this, this])
    (fun j l x m z => by rw [List.length_finRange] at l; exact globalRationalCochains_exact o y0 y1 (by omega) m z (by omega))
    (fun j l x => localRationalCochains_exact o (by simpa using l))
    (globalRationalCochains_exact o y0 y1 (by simp) (by have := (st [] (by simp)).2; rwa [kos, sub_zero] at this) cechDifferential_cechDifferential
      fun _ => by rw [map_sub, ← sub_self φ]; exact h.sub h')
  have q : E a = E _ := congrArg ε (nil_eq q)
  have z : E a = 0 := by
    obtain ⟨m, m0, h⟩ := nil_mem ha
    exact (smul_eq_zero.1 ((map_nsmul ε m (atNil a)).symm.trans (by rw [sec_nil y1 h, map_zero]))).resolve_left m0
  rw [z, eq_comm, map_sub, sub_eq_zero, map_sub] at q
  refine sub_eq_zero.1 (q.trans (StaircaseComplexes.kos_mem (H := E.ker) fun g K _ => (map_sub E _ _).trans (sub_eq_zero.2 ?_)))
  obtain ⟨G, an, e⟩ := exists_analyticAt_eq_atNil (hf K)
  change ε (atNil (act _ (f K))) = ε (atNil (f K))
  rw [atNil_act (hγ _).1, ← e, inv _ G an]

theorem stair_steps (hφ : φ ∈ ball X N y) {γ : Tor r →* GL n k} (hγ : ∀ g, γ g ∈ sym X N y φ) (o : Fin (r + 1) ≃ n × X.Φ)
    {I : Type} [MulAction (Tor r) I] (e : I → ChartCandidate (n × X.Φ)) (π : ChartCandidate (n × X.Φ) → I)
    (he : ∀ i, e i ∈ off X N φ) (πe : ∀ i, π (e i) = i) (eπ : ∀ U ∈ off X N φ, e (π U) = U) (sm : ∀ g i, e (g • i) = ChartCandidate.pull (X.gl (γ g)) (e i))
    {c : List I → Fn (n × X.Φ)} (eq : Equivariant (rep (X.gl.comp γ)) c) (cyc : ∀ s, cob c s = 0) (len : ∀ s, s.length ≠ r + 1 → c s = 0)
    (mem : ∀ s, c s ∈ rat (sec X N y (s.map e))) (pole : ∀ x, Pole (𝐞 x) o (off X N φ) (fun s => c (s.map π)) (φ x))
    {x : I} (hx : ‖X.ι ((e x).2 0)‖ = 1) : ∃ f, IsKoszulStaircase dC (fun i b => act (γ (gen i)) b - b) (globalRationalCochains X N y) (localRationalCochains X N y) (.finRange r) f ∧
      HasPoles o (dC (f [])) φ ∧ atNil (f (.finRange r)) = steps gen c x (.finRange r) [] := by
  let T : (List I → Fn (n × X.Φ)) →+ Cx X n N := .mk' (fun f => .ofFun fun s => f (s.map π)) fun _ _ => rfl
  have bk (s : List I) : (s.map e).map π = s := by simp [Function.comp_def, πe]
  have ev {P : _ → Prop} (h : ∀ s : List I, P (s.map e)) : ∀ᶠ s in far X n N, P s := mem_of_superset (mem_lift' (off_far hφ)) fun s hs => by
    have := h (s.map π); rwa [List.map_map, List.map_congr_left (f := e ∘ π) (g := id) fun U m => eπ U (hs U m), s.map_id] at this
  have dT (f) : dC (T f) = T (cob f) := (cechDifferential_coe _).trans (congrArg Germ.ofFun (funext fun s => (cob_map _ _ _).symm))
  have aT (i f) : T (op I gen (rep (X.gl.comp γ)) i f) = act (γ (gen i)) (T f) - T f := by
    rw [op_apply, map_sub, sub_left_inj]
    refine Eq.trans (Germ.coe_eq.2 (ev fun s => ?_)) (act_coe _ (hγ _).1).symm
    simp only [cochainRep_apply, List.map_map, Function.comp_def, ← map_inv γ, ← sm, πe]; rfl
  have st (J) : dC (T (steps gen c x J)) - kos (fun i b => act (γ (gen i)) b - b) (fun J => T (steps gen c x J)) J = T (if J.length = 0 then c else 0) := by
    rw [← cob_steps gen eq cyc x, map_sub, dT, StaircaseComplexes.kos_hom T (T' := fun i b => act (γ (gen i)) b - b) aT]
  have loc (t : List (Tor r)) : ∃ U, Orig X N U ∧ ∀ s, sec X N y (((x :: t.map (· • x)).map e) ++ s) = sec X N y (U :: s) := by
    induction t using List.reverseRecOn with
    | nil => exact ⟨e x, ⟨(he x).1, hx⟩, fun _ => rfl⟩
    | append_singleton t g ih =>
      obtain ⟨U, h, q⟩ := ih
      refine ⟨_, orig_mul h (orig_pull (tendsto_aut (hγ g).1) ⟨(he x).1, hx⟩), fun s => Eq.trans (by simp) ((q (e (g • x) :: s)).trans ?_)⟩
      simp only [sec, sm, den_cons, List.map_cons, List.sum_cons, add_assoc, mul_assoc]
  refine ⟨fun J => T (steps gen c x J), fun J hJ => ⟨coe_mem _ (ev fun s => ?_), ?_⟩, ?_, atNil_coe _⟩
  · rw [bk]
    refine chain_mem gen fun t l => ?_
    split_ifs with h
    · obtain ⟨U, h, q⟩ := loc t
      refine rat_map (.id _) (G' := stalk X N y (s.map e)) (le_iSup₂_of_le (f := fun U (_ : Orig X N U) => sec X N y (U :: s.map e)) U h ?_) (mem _)
      rw [← q, ← List.map_append]
      exact sec_mono (List.forall_mem_map.2 fun i _ => (he i).1) (List.subset_cons_self _ _)
    · exact len _ (by have := hJ.length_le; simp at this h ⊢; omega)
  · rw [st]; split_ifs with h
    · refine coe_mem _ (ev fun s => ?_)
      rw [bk, h, List.length_finRange, List.length_map]; split_ifs with l; exacts [mem s, len s l]
    · rw [map_zero]; exact zero_mem _
  · exact ⟨_, (st []).symm.trans (sub_zero _), _, off_far hφ, fun x => (pole x).poleAt fun U h => ok_of_isChart h.1⟩

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
