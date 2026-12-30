import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.Decomposition
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.Cones
noncomputable section
namespace ArtinAllFields.EF.An.RieszTheory
open CategoryTheory CochainComplex HomologicalComplex Sh Function
variable {Q G ι : Type} [CommRing Q] [Group G] {κ : Type 1}

section
variable {V K : ArtinAllFields.OperatorCalculus.Cx Q}

theorem semiconj_homologyMap {f : V ⟶ K} {a b} (h : a ≫ f = f ≫ b) (d) : Semiconj (hm f d) (hm a d) (hm b d) := sc_of (by simp only [← homologyMap_comp, h])

theorem exists_delta {f : V ⟶ V} (c : AsCone f K) (j : ℤ) : Exact (hm f j) (hm c.inr j) ∧ ∃ δ : K.homology j →ₗ[Q] V.homology (j + 1), Exact (hm c.inr j) δ ∧
    ∀ a g, f ≫ a = a ≫ f → c.Hom c a a g → Semiconj δ (hm g j) (hm a (j + 1)) := by
  have := HasDerivedCategory.standard (ModuleCat.{0} Q)
  have d := DerivedCategory.mappingCone_triangle_distinguished f
  have nat {T : Pretriangulated.Triangle (ArtinAllFields.OperatorCalculus.Cx Q)} (φ : T ⟶ T) : homologyMap φ.hom₃ j ≫ homologyδOfTriangle T j _ rfl = homologyδOfTriangle T j _ rfl ≫ homologyMap φ.hom₁ _ := by
    have := congrArg ((homologyFunctor (ModuleCat.{0} Q) (.up ℤ) 0).shiftMap · j (j + 1) (add_comm _ _)) φ.comm₃
    simp only [Functor.shiftMap_comp] at this
    exact (this.trans (Functor.shiftMap_comp' ..)).symm
  have a : Exact (hm f j) (hm (mappingCone.inr f) j) := exact_of (homologyMap_exact₂_of_distTriang _ d j)
  obtain ⟨δ, b, n⟩ : ∃ δ : _ →ₗ[Q] V.homology (j + 1), Exact (hm (mappingCone.inr f) j) δ ∧ ∀ a e, Semiconj δ (hm (mappingCone.map f f a a e) j) (hm a (j + 1)) :=
    ⟨_, exact_of (homologyMap_exact₃_of_distTriang _ d j _ rfl), fun a e => sc_of (nat (mappingCone.triangleMap _ _ _ _ e))⟩
  have inj : Injective (hm c.iso.hom j) := (ModuleCat.mono_iff_injective (homologyMap c.iso.hom j)).1 inferInstance
  have e : hm (mappingCone.inr f) j = hm c.iso.hom j ∘ₗ hm c.inr j := by rw [← c.inr_iso, hm, homologyMap_comp]; rfl
  rw [e] at a b
  exact ⟨fun v => (map_eq_zero_iff _ inj).symm.trans (a v), δ ∘ₗ hm c.iso.hom j, fun v => (b _).trans (exists_congr fun _ => inj.eq_iff), fun a g e h => (semiconj_homologyMap (h.iso e) j).trans (n a e)⟩

theorem sc_sum {H H' : ModuleCat.{0} Q} {f : H →ₗ[Q] H'} {a : κ → Module.End Q H} {b : κ → Module.End Q H'} (h : ∀ T, Semiconj f (a T) (b T)) (e : κ →₀ Q) :
    Semiconj f (Finsupp.linearCombination Q a e) (Finsupp.linearCombination Q b e) := fun v => by simp [Finsupp.linearCombination_apply, Finsupp.sum, fun T => h T v]
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* Q} (P : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx Q) (τ : κ → (P ⟶ P)) (Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) G))
  {V K : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G} (e : κ →₀ Q)

def eps (V) (d : ℤ) : Module.End Q ((P.obj V).homology d) := Finsupp.linearCombination Q (fun T => hm ((τ T).app V) d) e

def ops (d : ℤ) (a : ι) : Module.End Q ((P.obj fun i => (Z i).C).homology d) := hm (P.map fun i => (Z i).U a) d

structure Lifts (j : V ⟶ K) : Prop where
  out : ∀ (e : κ →₀ Q) (d : ℤ), let ε i := Finsupp.linearCombination Q (fun T => hm ((τ T).app K) i) e
    (∀ i > d, ε i = 0) → ∀ v, ∃ (k : ℕ) (w : _), hm (P.map j) d w = (ε d ^ k) v

theorem map_sq {f : V ⟶ K} {a : V ⟶ V} {b : K ⟶ K} (h : ∀ i, a i ≫ f i = f i ≫ b i) : P.map a ≫ P.map f = P.map f ≫ P.map b := by
  rw [← P.map_comp, ← P.map_comp]; exact congrArg _ (funext h)

theorem sc_eps (f : V ⟶ K) (d) : Semiconj (hm (P.map f) d) (eps P τ e V d) (eps P τ e K d) := sc_sum (fun T => semiconj_homologyMap ((τ T).naturality f).symm d) e

variable {P τ} [IsArtinianRing Q] [Fintype ι] {w : FreeAlgebra Q ι}

theorem Tri.step (t : Tri x P τ) {Z' : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) G)} (k) (c : ∀ i, AsCone ((Z i).U k) (Z' i).C) (h : ∀ a i, (c i).Hom (c i) ((Z i).U a) ((Z i).U a) ((Z' i).U a)) {d}
    (a : Fit (FreeAlgebra.lift Q (ops P Z d) w)) (b : Fit (FreeAlgebra.lift Q (ops P Z' d) w)) : (CoreLeNilpotentPart (ops P Z' d) w (eps P τ e _ d) → CoreLeNilpotentPart (ops P Z d) w (eps P τ e _ d)) ∧
    (CoreLeNilpotentPart (ops P Z (d + 1)) w (eps P τ e _ _) → ∀ v ∈ core (ops P Z' d) w .univ, ∃ j : ℕ, ∃ u ∈ core (ops P Z d) w .univ, hm (P.map fun i => (c i).inr) d u = (eps P τ e _ d ^ j) v) := by
  have fits {Z} (h : Fit (FreeAlgebra.lift Q (ops P Z d) w)) : Fits (ops P Z d) w := ⟨fun a b => semiconj_homologyMap (map_sq P fun i => (Z i).comm b a) d, h⟩
  have cm (Z) (a : ι) : Semiconj (eps P τ e _ d) (ops P Z d a) (ops P Z d a) := fun v => (sc_eps P τ e _ d v).symm
  obtain ⟨c', eq, o, n⟩ := t.cone (V := fun i => (Z i).C) (K := fun i => (Z' i).C) (fun i => (Z i).U k) (fun i => (c i).inr) c fun _ => rfl
  obtain ⟨x, δ, y, s⟩ := exists_delta c' d
  rw [eq] at x y
  have i (a) : Semiconj (hm (P.map fun i => (c i).inr) d) (ops P Z d a) (ops P Z' d a) := semiconj_homologyMap (map_sq P fun i => (h a i).1.symm) d
  exact ⟨(fits a).dead (cm Z) (k := k) x i (sc_eps P τ e _ d), fun z _ => (fits a).onto (fits b) y i (fun a => s _ _ (map_sq P fun i => (Z i).comm k a) (n _ _ (h a)))
    (sc_sum (fun T => s _ _ ((τ T).naturality _) (o T)) e) (cm Z') z⟩

theorem Tri.lifts (t : Tri x P τ) (L : List ι) (fit : ∀ l : List ι, l.length ≤ L.length → ∀ d, Fit (FreeAlgebra.lift Q (ops P (fun i => (Kos.cones l).obj (Z i)) d) w))
    (hw : FreeAlgebra.lift Q (0 : ι → Q) w = 0) (z : ∀ d a, ops P (fun i => (Kos.cones L).obj (Z i)) d a = 0) :
    Lifts P τ (V := fun i => (Z i).C) (K := fun i => ((Kos.cones L).obj (Z i)).C) fun i => (Z i).incl L := by
  refine ⟨fun e d up v => ?_⟩
  have m : v ∈ core (ops P (fun i => (Kos.cones L).obj (Z i)) d) w .univ := by
    refine ⟨mem_nil.2 ⟨1, ?_⟩, Submodule.mem_finsetInf.2 fun a _ => mem_nil.2 ⟨1, by rw [z]; rfl⟩⟩
    rw [show FreeAlgebra.lift Q (ops P (fun i => (Kos.cones L).obj (Z i)) d) = (Algebra.ofId Q _).comp (FreeAlgebra.lift Q 0) from FreeAlgebra.hom_ext (funext fun a => by simp [z]),
      AlgHom.comp_apply, hw, map_zero]; rfl
  replace up (i) (l : i > d) : CoreLeNilpotentPart (ops P (fun i => (Kos.cones L).obj (Z i)) i) w (eps P τ e _ i) := fun v _ => mem_nil.2 ⟨1, congr($(up i l) v)⟩
  change ∃ (k : ℕ) (u : _), _ = (eps P τ e _ d ^ k) v
  clear z
  induction L with
  | nil => exact ⟨0, v, congr(($((congrArg (homologyMap · d) (P.map_id fun i => (Z i).C)).trans (homologyMap_id _ d))).hom v)⟩
  | cons k l ih =>
    have s (d) := t.step (fun i => (Kos.cones l).obj (Z i)) e (Z' := fun i => (Kos.cones (k :: l)).obj (Z i)) k (fun _ => .std _)
      (fun a i => AsCone.std_hom (((Kos.cones l).obj (Z i)).comm k a)) (fit l (Nat.le_succ _) d) (fit _ le_rfl d)
    have dn (i l) := (s i).1 (up i l)
    obtain ⟨j, u, m, a⟩ := (s d).2 (dn _ (lt_add_one d)) v m
    obtain ⟨n, y, b⟩ := ih (fun l h => fit l (Nat.le_succ_of_le h)) u m dn
    have key {U V K : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G} {f : U ⟶ V} {g : V ⟶ K} {y u v} (a : hm (P.map g) d u = (eps P τ e _ d ^ j) v) (b : hm (P.map f) d y = (eps P τ e _ d ^ n) u) :
        hm (P.map (f ≫ g)) d y = (eps P τ e _ d ^ (n + j)) v := by
      rw [pow_add, Module.End.mul_apply, ← a, ← sc_pow (sc_eps P τ e g d), ← b, hm, P.map_comp, homologyMap_comp]; rfl
    exact ⟨_, y, key a b⟩

end ArtinAllFields.EF.An.RieszTheory
