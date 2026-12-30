import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Rigidity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.OneBranch
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfDivisibility
noncomputable section
namespace ArtinSoluble.L.Rep.CharacterDeformation
open Lines IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R A k : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  {S : Lev D.K} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k] [Algebra A R] {w : Place p} {γ g : D.GK}

theorem branch_inertia (b) (h : ↑g ∈ w.I) : D.branch R b g = 1 :=
  ArtinSoluble.R.Main.branch_eq_one _ b (D.K1_le_Kω (D.K1_unram w ⟨h, D.K_le_F g.2⟩))

section
variable (x : 𝔸 D.B Λ S →+* R) {r : MatRep D.GK (ZMod p) R}
variable (A) in
def Based : Prop :=
  ∃ j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A, IsLocalHom j ∧ ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a)

theorem chi_of_cl (h : toCl _ S.S g = 1) : chi x g = 1 := by
  change Units.map _ ((S.edge D.B).univ Λ (Torus.ofCl _ _ (toCl _ _ g))) = 1
  rw [h, map_one, map_one, map_one]

theorem chi_inertia (hw : w ∉ S.S) (h : ↑g ∈ w.I) : chi x g = 1 := chi_of_cl x (by rw [← cl_coe, cl_eq_one_of_mem_I hw h])

theorem tw_apply (b g) : tw x b r g = ((D.branch R b g).1 * x (univ D.B Λ S g)) • r g := rfl

theorem tw_map {R' : Type} [CommRing R'] (f : R →+* R') (b) : (tw x b r).map f = tw (f.comp x) b (r.map f) := by
  ext; simp [tw_apply]

variable {x}
theorem Based.cont (h : Based A x) : IsCont A fun g => (chi x g).1 := by
  obtain ⟨j, _, e⟩ := h
  exact ((((ArtinSoluble.R.Main.isCont_univChar (A := Λ)).comp (toTorus D.K.toSubgroup S.S).continuous).localHom j).map
    (Algebra.linearMap A R)).congr fun g => (e _).symm

theorem Based.isRep (h : Based A x) (hr : r.IsRep A S.S) (b) : (tw x b r).IsRep A S.S := by
  refine hr.twist (IsCont.mul ?_ h.cont) fun g ⟨w, a, e⟩ => by simp [chi_inertia x a e, branch_inertia b e]
  cases b
  exacts [.const 1, .of_isLocallyConstant ((ArtinSoluble.R.Moduli.isLocallyConstant_ω D.toR).comp fun u => ((u : ℤ) : R))]

variable (x) in
def Triv (w : Place p) : Prop := ∀ g : D.GK, ↑g ∈ w.D → chi x g = 1

theorem Triv.smul (h : Triv x w) (a : D.GK) : Triv x (a.1 • w) := fun g e => by
  have : (a⁻¹ * g * a).1 • w = w := by
    have e : g.1 • a.1 • w = a.1 • w := e
    simp [mul_smul, e]
  simpa using h _ this

theorem Based.triv (h : Based A x) (hw : w ∉ S.S) (f : w.IsFrob D.K g) (e : chi x g = 1) : Triv x w := fun a ha => by
  obtain ⟨b, m, e⟩ := f.D_le (isClosed_map_subtype (K := D.K) (H := (chi x).ker) (by
    convert h.cont.isClosed_eq (.const 1) using 1; ext; simp))
    (fun y m => ⟨⟨y, m.2⟩, chi_inertia x hw m.1, rfl⟩) ⟨g, e, rfl⟩ ⟨ha, a.2⟩
  exact Subtype.ext e ▸ m
end

variable {x : 𝔸 D.B Λ S →+* k} {r : MatRep D.GK (ZMod p) k} {b : Bool}
variable (x γ b A r) in
structure Gen : Prop extends IsWide x γ where
  base : Based A x
  rep : r.IsRep A D.pR
  spans : Submodule.span k (.range r) = ⊤
  det : ∀ g, chi x g ≠ 1 → (1 - tw x b r g).det ≠ 0 ∧ (1 - (tw x b r).tate A g⁻¹).det ≠ 0

theorem Gen.regular (h : Gen A γ x r b) {Z} (hZ : IsLevel D.K.toSubgroup Z) (le : S.S ⊆ Z) (n : ∀ w ∈ Z, w ∉ S.S → ¬ Triv x w) :
    Regular (K := D.K) A (tw x b r) Z where
  odd := D.p_ne_two
  complex := D.K_complex
  level := hZ
  tame := h.ram.imp fun v a => ⟨le a.1.1, fun e => a.1.2 (.inl e)⟩
  rep := (h.base.isRep (h.rep.mono (ArtinSoluble.R.Nine.pR_subset_of_isGoodModulus h.good)) b).mono le
  spans := ArtinSoluble.R.Nine.span_of_smul (.refl _ _) h.spans fun g => ⟨g, _, Units.ne_zero _, rfl⟩
  inv w hw := by
    obtain ⟨g, m, e⟩ : ∃ g : D.GK, ↑g ∈ w.D ∧ chi x g ≠ 1 := by
      by_cases s : w ∈ S.S
      · exact h.dec w s
      · by_contra! c; exact n w hw s c
    exact ⟨ArtinSoluble.R.Nine.localInv_eq_bot m (h.det g e).1, ArtinSoluble.R.Nine.localInv_eq_bot (g := g⁻¹) (w.D.inv_mem m) (h.det g e).2⟩

theorem Gen.reg (h : Gen A γ x r b) : Regular (K := D.K) A (tw x b r) S.S := h.regular S.level subset_rfl fun _ a n => (n a).elim

theorem Gen.pow_ne [IsDomain Λ] (h : Gen A γ x r b) (e : chi x g ≠ 1) {n} (hn : 0 < n) : (chi x g).1 ^ n - 1 ≠ 0 := by
  have := h.at_ne_zero e (Polynomial.X_pow_sub_C_ne_zero hn 1)
  rwa [map_one, map_sub, map_sub, map_pow, map_pow, map_one, map_one, at', Polynomial.aeval_X] at this

theorem Gen.sound [IsDomain Λ] (h : Gen A γ x r b) (hb : D.branch Λ b γ = 1) {l} (hl : IsLineMat 1 (r γ) l 0 0) :
    Sound x γ b A r l where
  good := h.good
  base := h.base
  rep := h.rep
  regular := (h.reg.forms_congr (Q := Empty.elim) (ℓ := 0) (ℓ' := 0) ⟨nofun, nofun, nofun⟩ nofun (.id A) (residue k) (fun _ => rfl)
    (fun _ => (AddMonoidHom.map_trace (residue k) _).symm) nofun).1
  ram := let ⟨v, a, g, m, e⟩ := h.ram; ⟨v, a, g, m, fun _ hn => (h.pow_ne e hn).isUnit⟩
  through := h.through
  branch := hb
  line := hl

end ArtinSoluble.L.Rep.CharacterDeformation
