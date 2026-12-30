import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferOfModules
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic

open Filter IsLocalRing Matrix

namespace ArtinSoluble

open Net Model

variable {p : ℕ} [Fact p.Prime] {A R G I ι α m n : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] [CommRing R] [Algebra A R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Fintype ι] [DecidableEq ι] {ρ : MatRep G ι R} {H H' : Subgroup G}

theorem MatRep.Cont.tends_lim (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (l : Ultrafilter α)
    (x : α → MonoidAlgebra ℤ G) : Tends A l (fun a => ρ.alg (x a)) (ρ.lim A l x) := by
  obtain ⟨F, _, _, _, r, f, hr, -, -, hf⟩ := exists_finite_alg hρ.isCont
  obtain ⟨φ, hφ⟩ := exists_limHom hp hr l
  refine Classical.epsilon_spec ⟨f (φ x), ?_⟩
  have := (hφ x).map f.toLinearMap
  simp only [AlgHom.toLinearMap_apply, hf] at this
  exact this

theorem MatRep.Cont.tends_det_block [Fintype n] [DecidableEq n] (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A)
    (l : Ultrafilter α) (D : α → Matrix n n (MonoidAlgebra ℤ G)) :
    Tends A l (fun a => (ρ.block (D a)).det) (ρ.limMat A l D).det :=
  .det fun i j => (hρ.tends_lim hp l fun a => D a i.1 j.1).map (Matrix.entryLinearMap A R i.2 j.2)

theorem MatRep.Cont.lim_extend (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (B : Type) [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [Algebra A B] [Algebra B R] [IsScalarTower A B R] [IsLocalHom (algebraMap A B)] (l : Ultrafilter α)
    (x : α → MonoidAlgebra ℤ G) : ρ.lim B l x = ρ.lim A l x :=
  have := (hρ.tends_lim hp l x).extend (IsCont.jacobson_le (algebraMap A B))
  Tends.unique (Classical.epsilon_spec ⟨_, this⟩) this

noncomputable def MatRep.Cont.limHom (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (l : Ultrafilter α) :
    (α → MonoidAlgebra ℤ G) →+* Matrix ι ι R where
  toFun := ρ.lim A l
  map_one' := (hρ.tends_lim hp l _).unique (by simpa using .const _)
  map_mul' x y := (hρ.tends_lim hp l _).unique (by simpa using (hρ.tends_lim hp l x).mul (hρ.tends_lim hp l y))
  map_zero' := (hρ.tends_lim hp l _).unique (by simpa using .const _)
  map_add' x y := (hρ.tends_lim hp l _).unique (by simpa using (hρ.tends_lim hp l x).add (hρ.tends_lim hp l y))

theorem MatRep.lim_const (l : Ultrafilter α) (x : MonoidAlgebra ℤ G) : ρ.lim A l (fun _ => x) = ρ.alg x :=
  have : Tends A (l : Filter α) _ _ := .const (ρ.alg x)
  Tends.unique (Classical.epsilon_spec ⟨_, this⟩) this

theorem Model.exists_isLim (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (hH : H ≤ MonoidHom.ker ρ) :
    ∃ (F : Type) (_ : Ring F) (_ : Algebra A F) (_ : Module.Finite A F) (r : G →* F) (f : F →ₐ[A] Matrix ι ι R) (φ : _),
      IsLim A r p φ ∧ (∀ g, f (r g) = ρ g) ∧ ∀ x, ρ.lim A (stages H) x = f (φ x) := by
  obtain ⟨F, _, _, _, r, f, hr, hk, hg, hf⟩ := exists_finite_alg hρ.isCont
  obtain ⟨φ, hφ⟩ := exists_limHom hp hr (stages H)
  refine ⟨F, _, _, ‹_›, r, f, φ, ⟨hp, hr, hk ▸ hH, hφ⟩, hg, fun x => (hρ.tends_lim hp _ x).unique ?_⟩
  have := (hφ x).map f.toLinearMap
  simp only [AlgHom.toLinearMap_apply, hf] at this
  exact this

theorem MatRep.Cont.lim_congr (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (hH : H ≤ MonoidHom.ker ρ)
    {x y : Stage H → MonoidAlgebra ℤ G} (h : ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X),
      s.Mod p π → π.asAlgebraHom (x s) = π.asAlgebraHom (y s)) : ρ.lim A (stages H) x = ρ.lim A (stages H) y := by
  obtain ⟨F, _, _, _, r, f, φ, L, -, k⟩ := Model.exists_isLim hρ hp hH
  rw [k, k, L.congr h]

theorem MatRep.Cont.virtProP (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) : QuotientIsVirtuallyProP p (MonoidHom.ker ρ) := by
  obtain ⟨F, _, _, _, r, f, hr, hk, -⟩ := exists_finite_alg hρ.isCont
  exact hk ▸ virtProP_ker hp hr

theorem MatRep.Cont.isClosed_ker' (hρ : ρ.Cont A) : IsClosed (MonoidHom.ker ρ : Set G) := hρ.isCont.isClosed_eq (.const 1)

namespace Net

theorem QuotientIsVirtuallyProP.inf [TotallyDisconnectedSpace G] [H.Normal] [H'.Normal] (a : QuotientIsVirtuallyProP p H) (b : QuotientIsVirtuallyProP p H')
    (hH : IsClosed (H : Set G)) (hH' : IsClosed (H' : Set G)) : QuotientIsVirtuallyProP p (H ⊓ H') := by
  have k : ∀ (H : Subgroup G) [H.Normal], IsClosed (H : Set G) → ∀ x,
      (∀ U : OpenNormalSubgroup G, H ≤ U.toSubgroup → x ∈ U) → x ∈ H := fun H _ hH x h => by
    by_contra hx
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hH.isOpen_compl.preimage (f := (x * ·)) (by fun_prop)) (by simpa)
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.1
      (h ⟨⟨H ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen⟩, Subgroup.sup_normal _ _⟩ le_sup_left)
    exact hV (V.inv_mem hb) (by simpa)
  obtain ⟨N, h1, h2⟩ := a
  obtain ⟨N', h1', h2'⟩ := b
  exact virtProP_of (N ⊓ N') (fun _ h => ⟨h1 h.1, h1' h.2⟩) fun g hg x hx =>
    ⟨k H hH x fun U hU => hx U (h2 U hU g hg.1), k H' hH' x fun U hU => hx U (h2' U hU g hg.2)⟩

theorem Eqns.bounded_cocycle (J : Set G) : (Eqns.cocycle J).Bounded :=
  ⟨{id}, le_rfl, Set.finite_singleton _, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ h _ => funext (h id rfl)⟩

theorem Eqns.bounded_symbol {Ω κ : Type} [MulAction G Ω] [Finite κ] (J : Set G) {Z : Set Ω} {v : κ → Ω}
    (hZ : ∀ z, z ∈ Z ↔ ∃ i, ∃ g : G, g • v i = z) : (Eqns.symbol J Z).Bounded := by
  have m : ∀ i, v i ∈ Z := fun i => (hZ _).2 ⟨i, 1, one_smul _ _⟩
  refine ⟨Set.range fun i g => (v i, g • v i), Set.range_subset_iff.2 fun i => Set.mem_biUnion (m i) rfl,
    Set.finite_range _, Set.range (Prod.map v v), Set.finite_range _, fun X _ A _ _ π b hb h1 h2 => ?_⟩
  rw [Eqns.sol_symbol] at hb
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty κ
  · exact funext fun t => hb.zero _ _ (by simp [hZ])
  refine hb.ext (symbols A π J Z).zero_mem (fun g z hz => ?_) (m i) (h1 _ ⟨i, rfl⟩) fun z hz => ?_ <;>
    obtain ⟨j, d, rfl⟩ := (hZ z).1 hz
  · exact (hZ _).2 ⟨j, g * d, mul_smul _ _ _⟩
  · exact ⟨d⁻¹, h2 _ ⟨(j, i), by simp⟩⟩

theorem Eqns.exists_determining (e : Eqns G I) (hH : QuotientIsVirtuallyProP p H)
    (hf : ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
      {b | e.Sol ℤ (fun g => π g) b}.Finite) :
    ∃ T : Finset I, ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
      ∀ b, e.Sol ℤ (fun g => π g) b → (∀ t ∈ T, b t = 0) → b = 0 := Model.exists_determining e hH hf

theorem Eqns.IsModel.presents [Fintype m] [Fintype n] {e : Eqns G I} {D : Stage H → Matrix m n (MonoidAlgebra ℤ G)}
    {u : Stage H → I → n → MonoidAlgebra ℤ G} (h : e.IsModel p D u) (he : e.Bounded) (hρ : ρ.Cont A)
    (hp : (p : A) ∈ maximalIdeal A) (hH : H ≤ MonoidHom.ker ρ) {F : Families A R I ι}
    (hF : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] b,
      e.Sol A (fun g => ρ.tensor M g) b ↔ b ∈ F M) :
    Presents F (ρ.limMat A (stages H) D) fun t => ρ.limRow A (stages H) fun s => u s t := by
  intro M _ _ _ _
  obtain ⟨E, _, _, _, r, f, φ, L, hr, hφ⟩ := Model.exists_isLim hρ hp hH
  obtain ⟨_, sm⟩ : ∃ _ : Module E (ι → M), ∀ (c : E) (x : ι → M), c • x = mvec (f c) x :=
    letI := Matrix.Module.matrixModule (ι := ι) (R := R) (M := M)
    ⟨Module.compHom _ f.toRingHom, fun _ _ => rfl⟩
  have : IsScalarTower A E (ι → M) := ⟨fun a c x => by rw [sm, sm]; ext; simp [mvec, Finset.smul_sum]⟩
  have k : ∀ {m : Type} (C : Stage H → m → n → MonoidAlgebra ℤ G) (x : n × ι → M),
      mvec ((netMat C).map φ) (Equiv.curry n ι M x) = fun t => mvec (ρ.limRow A (stages H) fun s => C s t) x := fun C x => by
    ext t i
    simp only [mvec, sm, Finset.sum_apply, Fintype.sum_prod_type, MatRep.limRow, hφ]
    rfl
  have g := (L.good (ι → M) h he).comp ((Equiv.curry n ι M).bijOn (s := {x | mvec (ρ.limMat A (stages H) D) x = 0}) fun x => by
    refine (Eq.congr_left (k D x)).trans ?_
    simp only [Set.mem_setOf_eq, funext_iff, Prod.forall]
    rfl)
  have a : (fun g => ⇑(act (ι → M) r g)) = fun g => ⇑(ρ.tensor M g) := funext₂ fun g x => by simp [sm, hr]
  simp only [a, hF] at g
  exact g.congr fun x _ => k u x

end Net

end ArtinSoluble
