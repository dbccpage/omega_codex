import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Point.NoNode
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.CuspidalExtension (ProPSurfaceGroup)

variable {p : ℕ} [Fact p.Prime] {A B : Type} [Group A] [TopologicalSpace A] [Group B]
  [TopologicalSpace B]

section Topological
variable [IsTopologicalGroup A] [IsTopologicalGroup B] {a b c d z : A}

theorem mem_cyc_self (a : A) : a ∈ Cyc a :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)

theorem cyc_le {H : Subgroup A} (hH : IsClosed (H : Set A)) (h : a ∈ H) : Cyc a ≤ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) hH

theorem map_mem_cyc (φ : A →* B) (hφ : Continuous φ) (h : a ∈ Cyc b) : φ a ∈ Cyc (φ b) :=
  cyc_le (H := (Cyc (φ b)).comap φ) ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
    (mem_cyc_self _) h

theorem eq_one_of_mem_cyc [T1Space A] (h : a ∈ Cyc b) (hb : b = 1) : a = 1 :=
  cyc_le (H := ⊥) isClosed_singleton hb h

theorem commute_of_mem_cyc [T2Space A] (ha : a ∈ Cyc c) (hb : b ∈ Cyc c) : Commute a b := by
  have key {x y : A} (hx : x ∈ Cyc c) (hy : Commute c y) : Commute x y :=
    Subgroup.mem_centralizer_singleton_iff.1 <|
      cyc_le (Set.isClosed_centralizer _) (Subgroup.mem_centralizer_singleton_iff.2 hy) hx
  exact key ha (key hb (.refl c)).symm

def GeneratesCentraliser (z d : A) : Prop := ∀ y, y ∈ Cyc z ↔ Commute y d

theorem GeneratesCentraliser.map (h : GeneratesCentraliser z d) (θ : A ≃ₜ* B) :
    GeneratesCentraliser (θ z) (θ d) := by
  refine θ.surjective.forall.2 fun y => Iff.trans ?_ ((h y).trans (commute_map_iff θ.injective).symm)
  exact ⟨fun hy => by simpa using map_mem_cyc (θ.symm : B →* A) θ.symm.continuous hy,
    map_mem_cyc (θ : A →* B) θ.continuous⟩

theorem GeneratesCentraliser.cyc_le [T2Space A] (h : GeneratesCentraliser z d) (hd : d ∈ Cyc c) :
    Cyc c ≤ Cyc z :=
  fun y hy => (h y).2 (commute_of_mem_cyc hy hd)

theorem GeneratesCentraliser.maxCyc [T2Space A] (h : GeneratesCentraliser z d) (hd : d ≠ 1) :
    MaxCyc z :=
  ⟨fun hz => hd (eq_one_of_mem_cyc ((h d).2 (.refl d)) hz),
    fun _ hc => h.cyc_le (hc ((h d).2 (.refl d)))⟩

def conj (N : Subgroup A) [N.Normal] (a : A) : N ≃ₜ* N where
  toMulEquiv := MulAut.conjNormal a
  continuous_toFun := continuous_induced_rng.2 (by simp only [Function.comp_def]; simp; fun_prop)
  continuous_invFun := continuous_induced_rng.2 (by simp only [Function.comp_def]; simp; fun_prop)

theorem coe_conj (N : Subgroup A) [N.Normal] (a : A) (n : N) : (conj N a n : A) = a * n * a⁻¹ := rfl

theorem map_eq_one_of_finite_orbit [T2Space B] {Γ : Subgroup (padicAbsGaloisGroup p)} {π : A →* Γ} {π' : B →* Γ}
    (f : A →* B) (hf : Function.Surjective f) (φ : π.ker →* π'.ker) (hφ : Continuous φ)
    (hfφ : ∀ y, (φ y : B) = f y) (hZ : ∀ d : π'.ker, d ≠ 1 → ∃ z, GeneratesCentraliser z d)
    (hB : AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π' Fin.elim0) {c : π.ker} (hc : AbsoluteGrothendieck.MarkedGraphOfGroups.HasFiniteConjClassOrbit π c) : φ c = 1 := by
  classical
  choose! Z hZ using hZ
  obtain ⟨S, hS⟩ := hc
  by_contra hne
  refine hB _ ((hZ _ hne).maxCyc hne) (fun ⟨i, _⟩ => i.elim0)
    ⟨S.image fun s => Z (φ s), hf.forall.2 fun e z hz => ?_⟩
  obtain rfl : z = conj π'.ker (f e) (Z (φ c)) := Subtype.ext hz
  obtain ⟨s, hs, t, ht⟩ := hS e (conj π.ker e c) rfl
  have hmem : conj π'.ker (f e) (φ c) ∈ Cyc (φ t * φ s * (φ t)⁻¹) := by
    have h : conj π'.ker (f e) (φ c) = φ (conj π.ker e c) := by ext; simp [coe_conj, hfφ]
    simpa [h] using map_mem_cyc φ hφ (ht.le (mem_cyc_self _))
  have hs1 : φ s ≠ 1 := fun h => hne (by simpa using eq_one_of_mem_cyc hmem (by simp [h]))
  have h₁ := (hZ _ hne).map (conj π'.ker (f e))
  have h₂ := (hZ _ hs1).map (conj π'.ker (φ t))
  have hcomm := commute_of_mem_cyc hmem (mem_cyc_self _)
  exact ⟨_, Finset.mem_image_of_mem _ hs, φ t,
    le_antisymm (h₂.cyc_le ((h₁ _).2 hcomm.symm)) (h₁.cyc_le ((h₂ _).2 hcomm))⟩

end Topological

theorem exists_generatesCentraliser [Pf A] {g n : ℕ} (S : ProPSurfaceGroup p g n A) (h : 2 < 2 * g + n) {d : A}
    (hd : d ≠ 1) : ∃ z, GeneratesCentraliser z d := by
  obtain ⟨x, -, hx, -⟩ := ProPGrothendieck.CuspidalExtension.finiteOrderExponent_CZ_holds p g n A S d h hd
  have key (y : A) (hy : Commute y d) : y ∈ Cyc (x (ofAdd 1)) := by
    obtain ⟨t, rfl⟩ := (hx y).1 hy
    refine PadicInt.denseRange_natCast.induction_on (p := fun t => x (ofAdd t) ∈ Cyc (x (ofAdd 1)))
      t.toAdd ((Subgroup.isClosed_topologicalClosure _).preimage
        (x.continuous.comp continuous_ofAdd)) fun m => ?_
    rw [← nsmul_one, ofAdd_nsmul, map_pow]
    exact pow_mem (mem_cyc_self _) m
  exact ⟨_, fun y => ⟨fun hy => commute_of_mem_cyc hy (key d (.refl d)), key y⟩⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.NoNode
