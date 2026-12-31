import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.WittDisc
import Gln.GaussianModel.ArthurParameters.Arithmetic.CocompactLattice
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Galleries

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] {w : List C.Node}

namespace Ground
variable (a : R →ₐ[𝔊.k] S) (g : GL n (𝔊.L R)) (h : GL n (𝔊.Δ R)) (γ : GL n 𝔊.F.K)

variable (𝔊) in
def σ : GL n (𝔊.L R) →* GL n (𝔊.L R) := GeneralLinearGroup.map L.σ

variable (𝔊) in
def map : GL n (𝔊.L R) →* GL n (𝔊.L S) := GeneralLinearGroup.map (L.map a)

variable (𝔊 R) in
def const : GL n 𝔊.F.K →* GL n (𝔊.L R) := GeneralLinearGroup.map (algebraMap _ _)

variable (𝔊) in
def incl : GL n (𝔊.Δ R) →* GL n (𝔊.L R) := GeneralLinearGroup.map (algebraMap _ _)

@[simp] theorem map_σ : 𝔊.map a (𝔊.σ g) = 𝔊.σ (𝔊.map a g) := by ext; exact L.map_σ ..
@[simp] theorem map_const : 𝔊.map a (𝔊.const R γ) = 𝔊.const S γ := by ext; exact L.map_const ..
@[simp] theorem σ_const : 𝔊.σ (𝔊.const R γ) = 𝔊.const R γ := by ext; exact L.σ_const ..
@[simp] theorem map_id : 𝔊.map (.id _ _) g = g := by ext; exact L.map_id ..
@[simp] theorem incl_map : 𝔊.incl (.map (Δ.map a) h) = 𝔊.map a (𝔊.incl h) := by ext; exact (L.map_algebraMap ..).symm

@[simp] theorem map_map {T : Type} [CommRing T] [Algebra 𝔊.k T] (b : S →ₐ[𝔊.k] T) : 𝔊.map b (𝔊.map a g) = 𝔊.map (b.comp a) g := by
  ext; exact L.map_map ..

variable [IsReduced R] [IsReduced S] {g}

theorem hom : (𝔊.disc R).Hom (𝔊.disc S) (Δ.map a) (L.map a) := ⟨Δ.map_t a, L.map_algebraMap a⟩
theorem hom_σ : (𝔊.disc R).Hom (𝔊.disc R) Δ.σ L.σ := ⟨Δ.σ_t, L.σ_algebraMap⟩
theorem map_mem (m : g ∈ G.I (𝔊.disc R)) : 𝔊.map a g ∈ G.I (𝔊.disc S) := (maps a).mem_group G m
theorem σ_mem (m : g ∈ G.I (𝔊.disc R)) : 𝔊.σ g ∈ G.I (𝔊.disc R) := (𝔊.maps_σ R).mem_group G m
theorem map_chain (μ j) : 𝔊.map a (G.chain (𝔊.disc R) w μ j) = G.chain (𝔊.disc S) w (μ.map (Δ.map a)) j := (hom a).chain ..
theorem σ_chain (μ j) : 𝔊.σ (G.chain (𝔊.disc R) w μ j) = G.chain (𝔊.disc R) w (μ.map Δ.σ) j := hom_σ.chain ..

theorem within_map {c} (p : (𝔊.disc R).Within c g) : (𝔊.disc S).Within c (𝔊.map a g) :=
  p.imp (fun h i j => (maps a).mem_pow (h i j)) fun h i j => (maps a).mem_pow (h i j)

theorem within_σ {c} (p : (𝔊.disc R).Within c g) : (𝔊.disc R).Within c (𝔊.σ g) :=
  p.imp (fun h i j => (𝔊.maps_σ R).mem_pow (h i j)) fun h i j => (𝔊.maps_σ R).mem_pow (h i j)

end Ground

namespace Carrier

variable (G 𝔊 w) in
structure Setup where
  small : ℕ
  joined : ∀ g ∈ G.scheme (𝔊.L 𝔊.k), (𝔊.disc 𝔊.k).Within (G.stride * w.length) (g⁻¹ * 𝔊.σ g) →
    ∃ γ ∈ G.points 𝔊.F.K, G.Joined (𝔊.disc 𝔊.k) small (𝔊.const _ γ) g
  radius : ℕ
  roomy : 100 * (small + w.length + 1) ≤ radius
  ramified : 100 * (G.stride * radius) ≤ 𝔊.r
  four_le : 4 ≤ 𝔊.F₀.f
  Γ : Subgroup (GL n 𝔊.F.K)
  lattice : G.IsLattice 𝔊.F.O Γ
  deep : ∀ δ ∈ Γ, ∀ γ ∈ G.points 𝔊.F.K, (𝔊.disc 𝔊.k).Within (100 * (G.stride * radius)) (𝔊.const _ (γ⁻¹ * δ * γ)) → δ = 1

variable (𝔖 : Setup G 𝔊 w) [IsReduced R] [IsReduced S]

variable (R) in
structure Shtuka where
  h : GL n (𝔊.Δ R)
  mem : 𝔊.incl h ∈ G.I (𝔊.disc R)
  μ : Gal (𝔊.Δ R)
  frame : GL n (𝔊.L R)
  scheme : frame ∈ G.scheme _
  near : ∃ γ ∈ G.points 𝔊.F.K, (𝔊.disc R).Within (4 * (G.stride * 𝔖.radius)) ((𝔊.const R γ)⁻¹ * frame)

variable {𝔖}

namespace Shtuka
variable (x y : Shtuka R 𝔖) (a : R →ₐ[𝔊.k] S) (j : ℕ)

def rel : GL n (𝔊.L R) := 𝔊.incl x.h * G.chain (𝔊.disc R) w x.μ j

def ch : GL n (𝔊.L R) := 𝔊.σ x.frame * x.rel j

def moves : R := Δ.res (x.μ j 1 0)

@[simps] def map : Shtuka S 𝔖 where
  h := .map (Δ.map a) x.h
  mem := incl_map a x.h ▸ map_mem a x.mem
  μ := x.μ.map (Δ.map a)
  frame := 𝔊.map a x.frame
  scheme := G.map_mem_scheme _ x.scheme
  near := x.near.imp fun _ p => ⟨p.1, by simpa using within_map a p.2⟩

@[simp] theorem rel_map : (x.map a).rel j = 𝔊.map a (x.rel j) := by simp [rel, map_chain, map]
@[simp] theorem family_chamber_map : (x.map a).ch j = 𝔊.map a (x.ch j) := by simp [ch]
@[simp] theorem moves_map : (x.map a).moves j = a (x.moves j) := by simp [moves]

structure Iso (J : Ideal R) where
  κ : GL n (𝔊.L R)
  last : 𝔊.σ κ * y.rel w.length = x.rel w.length * κ
  z : ℕ → ι → Rˣ
  torus : ∀ j ≤ w.length, G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ ((x.rel j)⁻¹ * 𝔊.σ κ * y.rel j)) (z j)
  u : Fin w.length → Rˣ
  succ (j : Fin w.length) : z (j + 1) = z j * fun i => u j ^ w[j].aff.root.co i
  agree : ∃ δ ∈ 𝔖.Γ, 𝔊.map (Ideal.Quotient.mkₐ _ J) y.frame = 𝔊.map (Ideal.Quotient.mkₐ _ J) (𝔊.const R δ * x.frame * κ)

end Shtuka

variable (R 𝔖) in
structure Family extends Shtuka R 𝔖 where
  J : Ideal R
  [complete : IsAdicComplete J R]
  radical : J.IsRadical
  frob : 𝔊.map (Ideal.Quotient.mkₐ _ J) (toShtuka.ch w.length) = 𝔊.map (Ideal.Quotient.mkₐ _ J) frame

attribute [instance] Family.complete

variable (R 𝔖) in
structure Path extends Shtuka R 𝔖 where
  frob : toShtuka.ch w.length = frame

def origin {k A σ : Type} [CommRing k] [CommRing A] [Algebra k A] : MvPowerSeries σ A →ₐ[k] A :=
  ⟨MvPowerSeries.constantCoeff, by simp [MvPowerSeries.algebraMap_apply]⟩

@[simp] theorem origin_apply {k A σ : Type} [CommRing k] [CommRing A] [Algebra k A] (f : MvPowerSeries σ A) : origin (k := k) f = f.constantCoeff := rfl

instance instIsReducedMvPowerSeries {σ A : Type} [CommRing A] [IsReduced A] : IsReduced (MvPowerSeries σ A) := ⟨fun f nil => MvPowerSeries.ext fun e =>
  IsNilpotent.eq_zero <| nilpotent_iff_mem_prime.2 fun P _ => Ideal.Quotient.eq_zero_iff_mem.1 <| by
    simpa using congr(MvPowerSeries.coeff e $((nil.map (MvPowerSeries.map (Ideal.Quotient.mk P))).eq_zero))⟩

theorem ker_constantCoeff {σ A : Type} [Finite σ] [CommRing A] : RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := A)) = .span (.range .X) := by
  classical
  have := Fintype.ofFinite σ
  refine le_antisymm (fun f (z : _ = 0) => ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 MvPowerSeries.constantCoeff_X))
  let first (e : σ →₀ ℕ) : Option σ := e.support.toList.head?
  let part (i) : MvPowerSeries σ A := fun e => if first e = some i then f.coeff e else 0
  have coeff (i e) : (part i).coeff e = if first e = some i then f.coeff e else 0 := rfl
  rw [show f = ∑ i, part i from MvPowerSeries.ext fun e => ?_]
  · refine sum_mem fun i _ => Ideal.mem_of_dvd _ (MvPowerSeries.X_dvd_iff.2 fun e h => (coeff i e).trans (ite_eq_right fun m => ?_)) (Ideal.subset_span ⟨i, rfl⟩)
    simpa [h] using List.mem_of_head? m
  · simp only [map_sum, coeff]
    cases h : first e
    · obtain rfl : e = 0 := by simpa [first] using h
      simpa using z
    · simp

instance instIsAdicCompleteMvPowerSeriesKerRingHomConstantCoeffOfFinite {σ A : Type} [Finite σ] [CommRing A] : IsAdicComplete (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := A))) (MvPowerSeries σ A) := by
  rw [ker_constantCoeff]; infer_instance

theorem map_eq_of_le {T : Type} [CommRing T] [Algebra 𝔊.k T] {R S : Type} [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] {a : R →ₐ[𝔊.k] S}
    (onto : Function.Surjective a) {b : R →ₐ[𝔊.k] T} (le : ∀ c, a c = 0 → b c = 0) {g h : GL n (𝔊.L R)} (e : 𝔊.map a g = 𝔊.map a h) :
    𝔊.map b g = 𝔊.map b h := by
  rw [← a.liftOfSurjective_comp onto b le, ← Ground.map_map, e, Ground.map_map]

namespace Path
variable (x : Path R 𝔖)

def family : Family R 𝔖 := { x with J := ⊥, radical := Ideal.isRadical_bot, frob := congrArg _ x.frob }

def map (a : R →ₐ[𝔊.k] S) : Path S 𝔖 := ⟨x.toShtuka.map a, by simp [x.frob]⟩

@[simp] theorem family_toShtuka : x.family.toShtuka = x.toShtuka := rfl
@[simp] theorem family_J : x.family.J = ⊥ := rfl
@[simp] theorem map_toShtuka (a : R →ₐ[𝔊.k] S) : (x.map a).toShtuka = x.toShtuka.map a := rfl

variable (R w) in
def coordinate (j : ℕ) : MvPowerSeries (Fin w.length) R := if l : j < w.length then .X ⟨j, l⟩ else 0

@[simp] theorem constantCoeff_coordinate (j) : (coordinate R w j).constantCoeff = 0 := by unfold coordinate; split <;> simp

def deform : Family (MvPowerSeries (Fin w.length) R) 𝔖 where
  toShtuka := { x.toShtuka.map (IsScalarTower.toAlgHom ..) with
    μ := fun j => (x.μ j).map (Δ.map (IsScalarTower.toAlgHom ..)) * SL2.lower (Δ.teich 𝔊 (coordinate R w j)) }
  J := RingHom.ker MvPowerSeries.constantCoeff
  radical _ := fun ⟨k, h⟩ => IsNilpotent.eq_zero ⟨k, by simpa using h⟩
  frob := map_eq_of_le (a := origin) (fun c => ⟨.C c, by simp⟩) (fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h) <| by
    have : origin.comp (IsScalarTower.toAlgHom 𝔊.k R (MvPowerSeries (Fin w.length) R)) = .id _ _ := by ext; simp [MvPowerSeries.algebraMap_apply]
    refine .trans ?_ (x.frob.trans (by simp [this]))
    simp [Shtuka.ch, Shtuka.rel, this, map_chain]
    congr; ext j a b : 2
    simp [Gal.map, this]

end Path

variable (𝔖) in
def Value : Type 1 := ∀ ⦃R : Type⦄ [CommRing R] [Algebra 𝔊.k R] [IsReduced R], Family R 𝔖 → R

structure IsSection (e : Fin w.length → ℤ) (f : Value 𝔖) : Prop where
  map {R S : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] (a : R →ₐ[𝔊.k] S)
    {x : Family R 𝔖} {y : Family S 𝔖} : x.map a = y.toShtuka → x.J ≤ y.J.comap a → f y = a (f x)
  iso {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {x y : Family R 𝔖} (i : x.Iso y.toShtuka x.J) :
    y.J = x.J → f y ^ 𝔊.q = (∏ j, i.u j ^ e j : Rˣ) * f x ^ 𝔊.q
  congr {R S T : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] [CommRing T] [Algebra 𝔊.k T]
    (a : R →ₐ[𝔊.k] T) (b : S →ₐ[𝔊.k] T) {x : Family R 𝔖} {y : Family S 𝔖} {N : Ideal T} : IsNilpotent N → N.IsRadical → x.J ≤ N.comap a →
    y.J ≤ N.comap b → x.h.1.map (Δ.map a) = y.h.1.map (Δ.map b) → (∀ j < w.length, (x.μ j).map (Δ.map a) = (y.μ j).map (Δ.map b)) →
    𝔊.map ((Ideal.Quotient.mkₐ _ N).comp a) x.frame = 𝔊.map ((Ideal.Quotient.mkₐ _ N).comp b) y.frame → a (f x) = b (f y)

variable (𝔖) in
structure System where
  σ : Type
  [fintype : Fintype σ]
  weight : Fin w.length → ℤ
  val : σ → Value 𝔖
  isSection (i) : IsSection weight (val i)
  free (z : Path 𝔊.k 𝔖) : ∃ i, val i z.family ≠ 0

attribute [instance] System.fintype

def Path.Moves (δ : GL n 𝔊.F.K) (y z : Path 𝔊.k 𝔖) : Prop := ∀ j ≤ w.length, (𝔊.const _ δ * y.ch j)⁻¹ * z.ch j ∈ G.I (𝔊.disc 𝔊.k)

structure Embeds {τ : Type} (S : τ → System 𝔖) : Prop where
  separates (y z : Path 𝔊.k 𝔖) : (∀ s, ∃ c, ∀ i, (S s).val i z.family = c * (S s).val i y.family) → ∃ δ ∈ 𝔖.Γ, y.Moves δ z
  immersion (z : Path 𝔊.k 𝔖) (v : Fin w.length → 𝔊.k) :
    (∀ s, ∃ c, ∀ i, ∑ j, v j * ((S s).val i z.deform).coeff (.single j 1) = c * (S s).val i z.family) → v = 0

variable (𝔊 w) in
def hodgeWeight (a : C.Node → ℕ) (j : ℕ) : Fin w.length → ℤ := fun l => -(a w[l] * if l < j then 1 else 𝔊.q : ℕ)

end Carrier
end ArthurParameters
