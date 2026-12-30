import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Primitives.GeneralPosition
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
open ArtinSoluble.Z.K (Af Pl idem cob prism cob_cons cob_map map_cob cob_congr cob_apply cob_add cob_sub cob_smul cob_comm cob_cob cob_zero cob_mem)
open Kron hiding IsRes
open Matrix Filter Topology
open Ch.Shuffle (cob₂ cob_sign)
variable {p g : ℕ} {E k J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [Fintype J] [DecidableEq J]
  {P : Set (Pl E)} {χ : Eˣ →* k} {y : J → Af E} {S T : Set (J → E)} {U : Set (J → Af E)}
open ArtinSoluble.Z.K (prism_mem map_prism cob_prism prism_sub)
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {b : List (LVx E J) → M} {t : List (J → E)}

theorem prism_nat {V V' I I' : Type} {f g : V → I} {f' g' : V' → I'} (h : V' → V) (k : I' → I) (c : List I → M) (s : List V')
    (a : ∀ x, f (h x) = k (f' x)) (b : ∀ x, g (h x) = k (g' x)) : prism f g c (s.map h) = prism f' g' (fun t => c (t.map k)) s := by
  induction s generalizing c <;> simp [prism, Function.comp_def, *]

theorem prism_van {A : LVx E J → Prop} {f} (st : ∀ x, A x → A (f x)) (h : ∀ r : List _, (∀ x ∈ r, A x) → b r = 0) (r : List _) (a : ∀ x ∈ r, A x) :
    prism id f b r = 0 :=
  prism_mem (S := (⊥ : AddSubgroup M)) fun q m _ => h q fun z k => by obtain ⟨x, l, rfl | rfl⟩ := m z k; exacts [a _ l, st _ (a _ l)]

def grow (v : J → E) (x : LVx E J) : LVx E J := (x.1, (E ∙ v) ⊔ x.2)

def rr : List (J → E) → (List (LVx E J) → M) →+ List (LVx E J) → M
  | [] => .id _
  | v :: t => (rr t).comp (.ofMapSub (prism id (grow v)) fun _ _ => funext (prism_sub _ _))

theorem iteratedPrism_cons (v) : rr (v :: t) b = rr t (prism id (grow v) b) := rfl

theorem iteratedPrism_induction (Q : (List (LVx E J) → M) → Prop) (st : ∀ v ∈ t, ∀ b, Q b → Q (prism id (grow v) b)) (h : Q b) : Q (rr t b) := by
  induction t generalizing b with
  | nil => exact h
  | cons v t ih => exact ih (fun v m => st v (by simp [m])) (st v (by simp) b h)

theorem map_prismSum (f : M →+ N) (s) : f (rr t b s) = rr t (fun r => f (b r)) s := by
  induction t generalizing b with
  | nil => rfl
  | cons v t ih => simp only [iteratedPrism_cons, ih, map_prism]

theorem iteratedPrism_map_gl (γ : GL J E) (s) : rr (t.map γ.val.mulVec) b (List.map (actVx γ) s) = rr t (fun r => b (r.map (actVx γ))) s := by
  induction t generalizing b with
  | nil => rfl
  | cons v t ih =>
    rw [List.map_cons, iteratedPrism_cons, iteratedPrism_cons, ih]
    exact congrArg (rr t · s) (funext fun r => prism_nat _ _ _ _ (fun _ => rfl) fun x => by simp [grow, actVx, Submodule.map_span])

theorem iteratedPrism_cob (h : ∀ v ∈ t, ∀ r : List (LVx E J), (∀ x ∈ r, v ∈ x.2) → b r = 0) (s) : rr t (cob b) s = -cob₂ (rr · b) t s := by
  induction t generalizing b with
  | nil => simp [rr, cob₂]
  | cons v t ih =>
    have : prism id (grow v) (cob b) = -b - cob (prism id (grow v) b) := funext fun r => by
      simp [cob_prism, h v (by simp) (r.map (grow v)) (List.forall_mem_map.2 fun _ _ => Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))]
    rw [iteratedPrism_cons, this, map_sub, map_neg, Pi.sub_apply, ih fun w m => prism_van (fun _ => Submodule.mem_sup_right) (h w (by simp [m]))]
    simp only [cob₂, cob_cons, iteratedPrism_cons, List.length_cons, Pi.neg_apply]; module

theorem iteratedPrism_ofFn_eq_kuhn (e : Fin g → J → E) : rr (.ofFn e) b [(1, ⊥)] = kuhn b fun T : Finset (Fin g) => (1, .span E (e '' T)) := by
  induction g generalizing b with
  | zero => simp [kuhn_point, rr]
  | succ n ih =>
    rw [List.ofFn_succ, iteratedPrism_cons, ih]; symm
    apply kuhn_succ <;> simp [grow, Set.image_image, Set.image_insert_eq, Submodule.span_insert]

theorem exists_prisms {c} (h : (lin J P χ).IsCocycle g c) (o : Fin g ≃ J) : ∃ H : List (J → E) → List (GL J E) → Set (J → Af E) → k,
    (∀ s U, H [] s U = prism (·, ⊥) (·, ⊤) (c · U) s) ∧ (∀ t s, IsDist (punct P) (H t s)) ∧ (∀ t U, H t [] U = 0) ∧ ∀ U, IsTest (punct P) U →
    (∀ (γ : GL J E) t s, χ γ.det * H (List.map γ.val.mulVec t) (List.map (γ * ·) s) (act P γ '' U) = H t s U) ∧
    (∀ t s : List _, U ⊆ gen k P {v | v ∈ t} → Submodule.span E {v | v ∈ t} ≠ ⊤ → cob₂ (H · · U) t s = 0) ∧
    (U ⊆ gen k P (.range (std E)) → cob₂ (H · · U) (.ofFn fun i => std E (o i)) [1] = cube o c U) := by
  refine ⟨fun t s U => rr t (prism id (·.1, ⊤) (c · U)) (s.map (·, ⊥)), fun s U => ?_, fun t s => ?_, fun t U => iteratedPrism_induction (· [] = 0) (fun _ _ _ _ => rfl) rfl, fun U x => ?_⟩
  · exact (prism_nat (f' := (·, ⊥)) (g' := (·, ⊤)) _ id (c · U) s (fun _ => rfl) fun _ => rfl).trans (by simp)
  · have d : IsDist (punct P) (rr t (prism id (·.1, ⊤) c) (s.map (·, ⊥))) := iteratedPrism_induction (fun b => ∀ r, b r ∈ dists k (punct P))
      (fun _ _ _ d _ => prism_mem fun r _ _ => d r) (fun _ => prism_mem fun r _ _ => h.dist r trivial) _
    refine d.congr fun U _ => Eq.symm ((map_prismSum (Pi.evalAddMonoidHom (fun _ => k) U) _).trans ?_)
    simp only [map_prism]; rfl
  have z (r : List (LVx E J)) (n : ∀ y ∈ U, y ∉ stable P (r.map Prod.snd)) : c r U = 0 := h.supp r U trivial x (Set.disjoint_left.2 n)
  have key (t) (s : List (GL J E)) (m : U ⊆ gen k P {v | v ∈ t}) :
      cob₂ (fun t s => rr t (prism id (·.1, ⊤) (c · U)) (s.map (·, ⊥))) t s = rr t (c · U) (s.map (·, ⊥)) := by
    have a : cob (prism id (·.1, ⊤) (c · U)) = -(c · U) := funext fun r => by
      rw [cob_prism, z _ fun y u s => ((mem_punct_iff P y).1 (x.sub u)).1 (top_unique fun f _ => s.1 f (by simp +contextual [eq_comm])),
        prism_van (A := fun _ => True) (fun _ => id) (fun r _ => h.closed r U trivial x) r (by simp)]; simp
    have := iteratedPrism_cob (t := t) (b := prism id (·.1, ⊤) (c · U)) (fun v k => prism_van (fun _ _ => Submodule.mem_top) fun r a =>
      z r fun y u s => (m u).1 v k (s.1 v (List.forall_mem_map.2 a))) (s.map (·, ⊥))
    rw [a, map_neg, Pi.neg_apply, neg_inj] at this
    rw [this, cob₂, cob₂, cob_map]
  refine ⟨fun γ t s => ?_, fun t s m n => (key t s m).trans ?_,
    fun m => (key _ _ (m.trans (gen_anti fun v k => let ⟨_, e⟩ := List.mem_ofFn.1 k; ⟨_, e⟩))).trans (iteratedPrism_ofFn_eq_kuhn _)⟩
  · dsimp only
    rw [show (s.map (γ * ·)).map (·, ⊥) = (s.map (·, ⊥)).map (actVx γ) by simp [actVx], iteratedPrism_map_gl]
    refine (map_prismSum (AddMonoidHom.mulLeft (χ γ.det)) _).trans (congrArg (rr t · (s.map (·, ⊥))) (funext fun r => ?_))
    rw [prism_nat (f' := id) (g' := (·.1, ⊤)) (actVx γ) (actVx γ), map_prism]
    exacts [congrArg (prism _ _ · r) (funext fun q => h.sym _ ⟨γ, rfl⟩ q U trivial x), fun _ => rfl, fun _ => Prod.ext rfl (Lin.latIso γ).map_top.symm]
  refine iteratedPrism_induction (∀ r : List (LVx E J), (∀ x ∈ r, x.2 ≤ .span E {v | v ∈ t}) → · r = 0)
    (fun v k _ => prism_van fun _ => sup_le (Submodule.span_mono (by simpa))) (fun r a => z r fun y u s => ?_) _ (List.forall_mem_map.2 fun _ _ => bot_le)
  obtain ⟨ξ, n, e⟩ := (m u).2 _ le_rfl n
  exact n (killed_le (s.2 ξ (List.forall_mem_map.2 fun x l _ f => Submodule.span_le (p := Lin.kr ξ).2 e (a x l f))))

theorem cube_pi {c} {μ : Set (Af E) → k} (h : HasSymbol P μ c) (o : Fin g ≃ J) :
    ∃ u : k, u ≠ 0 ∧ ∀ V : J → Set (Af E), (∀ i, IsTest (punct P) (V i)) → cube o c (Set.univ.pi V) = u * ∏ i, μ (V i) := by
  obtain rfl : g = Fintype.card J := by simpa using Fintype.card_congr o
  obtain ⟨u, h⟩ := h
  have ne (u : ℤˣ) : ((u : ℤ) : k) ≠ 0 := (u.isUnit.map (Int.castRingHom k)).ne_zero
  refine ⟨_, div_ne_zero (ne (Equiv.Perm.sign (o.trans (Fintype.equivFin J)))) (ne u), fun V t => ?_⟩
  rw [← h.pi V t, ← mul_assoc, div_mul_cancel₀ _ (ne u), ← zsmul_eq_mul, cube, cube, ← kuhn_perm]; simp [Set.image_image]

end ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
