import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def wf (x y : Fin 4 → ℤ_[p]) : ℤ_[p] := x 0 * y 1 - y 0 * x 1 + (x 2 * y 3 - y 2 * x 3)

def PadicHeisenbergGroup₂ (p : ℕ) [Fact p.Prime] : Type := (Fin 4 → ℤ_[p]) × ℤ_[p]

instance : TopologicalSpace (PadicHeisenbergGroup₂ p) := inferInstanceAs (TopologicalSpace ((Fin 4 → ℤ_[p]) × ℤ_[p]))
instance : CompactSpace (PadicHeisenbergGroup₂ p) := inferInstanceAs (CompactSpace ((Fin 4 → ℤ_[p]) × ℤ_[p]))
instance : T2Space (PadicHeisenbergGroup₂ p) := inferInstanceAs (T2Space ((Fin 4 → ℤ_[p]) × ℤ_[p]))
instance : TotallyDisconnectedSpace (PadicHeisenbergGroup₂ p) :=
  inferInstanceAs (TotallyDisconnectedSpace ((Fin 4 → ℤ_[p]) × ℤ_[p]))
def hm (x : Fin 4 → ℤ_[p]) (z : ℤ_[p]) : PadicHeisenbergGroup₂ p := (x, z)
def h1 (a : PadicHeisenbergGroup₂ p) : Fin 4 → ℤ_[p] := Prod.fst a
def h2 (a : PadicHeisenbergGroup₂ p) : ℤ_[p] := Prod.snd a
@[simp] theorem heisenberg_mk_fst (x : Fin 4 → ℤ_[p]) (z : ℤ_[p]) : h1 (hm x z) = x := rfl
@[simp] theorem heisenberg_mk_snd (x : Fin 4 → ℤ_[p]) (z : ℤ_[p]) : h2 (hm x z) = z := rfl
theorem hs_ext {a b : PadicHeisenbergGroup₂ p} (e1 : h1 a = h1 b) (e2 : h2 a = h2 b) : a = b := Prod.ext e1 e2
instance : Mul (PadicHeisenbergGroup₂ p) := ⟨fun a b => hm (h1 a + h1 b) (h2 a + h2 b + wf (h1 a) (h1 b))⟩
instance : One (PadicHeisenbergGroup₂ p) := ⟨hm 0 0⟩
instance : Inv (PadicHeisenbergGroup₂ p) := ⟨fun a => hm (-h1 a) (-h2 a)⟩
@[simp] theorem h1_mul (a b : PadicHeisenbergGroup₂ p) : h1 (a * b) = h1 a + h1 b := rfl
@[simp] theorem h2_mul (a b : PadicHeisenbergGroup₂ p) : h2 (a * b) = h2 a + h2 b + wf (h1 a) (h1 b) := rfl
@[simp] theorem h1_one : h1 (1 : PadicHeisenbergGroup₂ p) = 0 := rfl
@[simp] theorem h2_one : h2 (1 : PadicHeisenbergGroup₂ p) = 0 := rfl
@[simp] theorem h1_inv (a : PadicHeisenbergGroup₂ p) : h1 a⁻¹ = -h1 a := rfl
@[simp] theorem h2_inv (a : PadicHeisenbergGroup₂ p) : h2 a⁻¹ = -h2 a := rfl
instance : Group (PadicHeisenbergGroup₂ p) := Group.ofLeftAxioms
  (fun a b c => hs_ext (by simp [add_assoc]) (by simp [wf]; ring))
  (fun a => hs_ext (by simp) (by simp [wf]))
  (fun a => hs_ext (by simp) (by simp [wf]))
theorem h1_cont : Continuous (h1 : PadicHeisenbergGroup₂ p → Fin 4 → ℤ_[p]) := continuous_fst
theorem h2_cont : Continuous (h2 : PadicHeisenbergGroup₂ p → ℤ_[p]) := continuous_snd
theorem continuous_heisenberg_mk {X : Type} [TopologicalSpace X] {f : X → Fin 4 → ℤ_[p]} {g : X → ℤ_[p]}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x : X => hm (f x) (g x) := hf.prodMk hg
theorem wf_cont {X : Type} [TopologicalSpace X] {f g : X → Fin 4 → ℤ_[p]}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x : X => wf (f x) (g x) := by
  unfold wf
  fun_prop
instance : IsTopologicalGroup (PadicHeisenbergGroup₂ p) where
  continuous_mul := continuous_heisenberg_mk ((h1_cont.comp continuous_fst).add (h1_cont.comp continuous_snd))
    (((h2_cont.comp continuous_fst).add (h2_cont.comp continuous_snd)).add
      (wf_cont (h1_cont.comp continuous_fst) (h1_cont.comp continuous_snd)))
  continuous_inv := continuous_heisenberg_mk h1_cont.neg h2_cont.neg

def hexp (a : PadicHeisenbergGroup₂ p) : Multiplicative ℤ_[p] →* PadicHeisenbergGroup₂ p := MonoidHom.mk'
  (fun t => hm (Multiplicative.toAdd t • h1 a) (Multiplicative.toAdd t * h2 a))
  fun s t => hs_ext (by simp [add_smul]) (by simp [wf]; ring)
theorem continuous_heisenberg_exp (a : PadicHeisenbergGroup₂ p) : Continuous (hexp a) :=
  continuous_heisenberg_mk (continuous_toAdd.smul continuous_const) (continuous_toAdd.mul continuous_const)
theorem heisenbergExp_one (a : PadicHeisenbergGroup₂ p) : hexp a (Multiplicative.ofAdd 1) = a := hs_ext (one_smul _ _) (one_mul _)

theorem heisenberg_snd_padicPow {a w : PadicHeisenbergGroup₂ p} {u : ℤ_[p]} (h : IsPadicPower₄ p a u w) : h2 w = u * h2 a := by
  rw [padicPower_unique h ⟨hexp a, continuous_heisenberg_exp a, heisenbergExp_one a, rfl⟩]
  rfl

theorem hs_prop : ProP p (PadicHeisenbergGroup₂ p) := by
  intro N hN hn
  have := N.quotient_finite_of_isOpen hN
  refine IsPGroup.iff_card.1 fun q => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have h0 : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have h3 := ((continuous_heisenberg_exp a).comp continuous_ofAdd).continuousAt.tendsto.comp h0
  have h4 : hexp a (Multiplicative.ofAdd 0) ∈ (N : Set (PadicHeisenbergGroup₂ p)) := by
    rw [ofAdd_zero, map_one]; exact N.one_mem
  obtain ⟨k, hk⟩ := (h3.eventually (hN.mem_nhds h4)).exists
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← heisenbergExp_one a, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  rw [Nat.cast_pow]
  exact hk

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
