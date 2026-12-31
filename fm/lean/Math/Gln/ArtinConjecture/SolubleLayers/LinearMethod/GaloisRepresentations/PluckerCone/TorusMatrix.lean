import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone.WideLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.IrreducibleDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.LocalInvariants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.TameQuotients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginKuriharaRelation
noncomputable section
namespace ArtinSoluble.L.Rep.PluckerCone
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ Λ' O R A k ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ']
  [PComplete p Λ'] [CommRing O] [CommRing R] [CommRing A] [Algebra A R] [Field k] {S T : Lev D.K} {Q : ι → Marked p}
  {θ : Sys D Λ} {ρ : Det D.GK (ZMod p) Λ} {a : Λ} {x : 𝔸 D.B Λ S →+* R} {ξ : 𝔸 D.B Λ S →+* k} {r : MatRep D.GK (ZMod p) R} {ℓ : ι → ZMod p → R}

variable (θ ρ S Q a) in
structure Site : Prop extends IsNew D.K S.S Q where
  room : Room S Q
  det : IsDet ρ θ.H
  ne : Nonempty ι
  unr : ∀ i, (Q i).w.I ≤ D.K
  good : ∀ i, D.Good (Q i).w
  ell : ∀ i, D.B.ell (Q i).φ = 0
  root : ∀ i, (θ.H (Q i).w).eval 1 = 0
  branch : ∀ i, D.branch Λ θ.b (frobeniusElements₂ D Q i) = 1
  gram : ∃ e, (ρ.gram e).det ∣ a
  simple : ∀ i, (ρ.poly (frobeniusElements₂ D Q i)).derivative.eval 1 ∣ a

variable (ρ Q x A r ℓ) in
structure At : Prop where
  base : ∃ j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A, IsLocalHom j ∧ ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a)
  det : ρ.map (x.comp (algebraMap Λ _)) = .of r
  line : ∀ i, IsLineMat 1 (r (frobeniusElements₂ D Q i)) (ℓ i) 0 0

variable (θ ρ) in
def _root_.ArtinSoluble.L.Rep.Sys.TorusGaloisFormMatrix : Prop :=
  ∀ ⦃S : Lev D.K⦄ ⦃ι k A : Type⦄ [Fintype ι] [DecidableEq ι] [Field k] [CommRing A] [CA.IsCNL A] [Algebra A k] ⦃Q : ι → Marked p⦄ ⦃a⦄
    ⦃ξ : 𝔸 D.B Λ S →+* k⦄ ⦃r ℓ d⦄, Site S Q θ ρ a → a ≠ 0 → RingHom.ker ξ = thru Λ S (.range (frobeniusElements₂ D Q)) → IsFrac ξ → At A Q ρ ξ r ℓ →
    Fintype.card (PluckerIndex D.K (ZMod p)) ≤ (forms (K := D.K) A (tw ξ θ.b r) S.S Q ℓ).finrank k → θ.IsKurihara₂ ξ Q d → d ∈ forms (K := D.K) A (tw ξ θ.b r) S.S Q ℓ

scoped instance cnl : CA.IsCNL (Iwasawa Λ (Torus D.K.toSubgroup S.S)) := {}

theorem thru_le {G} : thru Λ S G ≤ RingHom.ker x ↔ ∀ g ∈ G, chi x g = 1 :=
  Ideal.span_le.trans <| Set.image_subset_iff.trans <| forall₂_congr fun _ _ => (RingHom.sub_mem_ker_iff x).trans (by rw [map_one, Units.ext_iff]; rfl)

theorem chi_push (le : S.S ⊆ T.S) (f : Λ' →+* Λ) [IsLocalHom f] : chi (x.comp (Fix.push D.B T S le_rfl le f)) = chi x :=
  MonoidHom.ext fun g => Units.ext (congrArg x (Fix.push_univ _ _ _ g))

theorem tw_push (le : S.S ⊆ T.S) (f : Λ' →+* Λ) [IsLocalHom f] (b) : tw (x.comp (Fix.push D.B T S le_rfl le f)) b r = tw x b r := by
  rw [tw, chi_push, tw]

theorem tw_comp (f : R →+* O) (b) : tw (f.comp x) b (r.map f) = (tw x b r).map f := by ext; simp [tw, chi]

theorem tw_eq {b g} (hb : D.branch Λ b g = 1) (h : chi x g = 1) : tw x b r g = r g := by
  have := D.map_branch (x.comp (algebraMap Λ _)) b g
  rw [hb, Units.val_one, map_one] at this
  simp [tw, h, ← this]

theorem det_comp (h : ρ.map (x.comp (algebraMap Λ _)) = .of r) (f : R →+* O) : ρ.map ((f.comp x).comp (algebraMap Λ _)) = .of (r.map f) := by
  rw [RingHom.comp_assoc, ← Det.map_map, h, Det.map_of]; rfl

theorem At.push {ρ : Det D.GK (ZMod p) Λ'} {f : Λ' →+* Λ} [IsLocalHom f] (h : At A Q (ρ.map f) x r ℓ) (le : S.S ⊆ T.S) :
    At A Q ρ (x.comp (Fix.push D.B T S le_rfl le f)) r ℓ := by
  obtain ⟨j, _, hj⟩ := h.base
  obtain ⟨j', _, hj'⟩ := Fix.push_iwasawa (B := D.B) le_rfl le f
  refine ⟨⟨j.comp j', RingHom.isLocalHom_comp j j', fun a => (congrArg x (hj' a)).trans (hj _)⟩, ?_, h.line⟩
  rw [← h.det, Det.map_map]
  exact congrArg ρ.map (RingHom.ext fun a => congrArg x (Fix.push_algebraMap _ _ _ a))

theorem At.residue [IsLocalRing R] (h : At A Q ρ x r ℓ) : At A Q ρ ((residue R).comp x) (r.map (residue R)) fun i => residue R ∘ ℓ i :=
  ⟨h.base.imp fun _ h => ⟨h.1, fun a => congrArg (IsLocalRing.residue R) (h.2 a)⟩, det_comp h.det _,
    fun i => by simpa using (h.line i).map (IsLocalRing.residue R)⟩

namespace Site
variable (s : Site S Q θ ρ a)
include s

theorem pivot (i) : Fix.IsPivot D.B D.toR ρ (frobeniusElements₂ D Q i) := by
  have f : (Q i).w.IsFrob D.K (frobeniusElements₂ D Q i) := (coe_φ (s.deep i)).symm ▸ (s.deep i).isFrob
  have l : D.B.ell (frobeniusElements₂ D Q i) = 0 := (coe_φ (s.deep i)).symm ▸ s.ell i
  exact ⟨(D.good_iff (s.good i).1 f).1 (s.good i), (s.deep i).deep.2 ⟨f.mem_D, f.1⟩, l,
    s.det.frob _ (s.not_mem i <| s.room.good.R_subset ·) (s.good i) (s.deep i).deep _ f l ▸ s.root i⟩

theorem irr {I : Ideal Λ} (h : a ∉ I) : ρ.IrreducibleAt ⊤ I := s.gram.imp fun _ d => ⟨fun _ => trivial, fun m => h (I.mem_of_dvd d m)⟩

theorem lines [IsLocalRing R] (u : IsUnit (x (algebraMap Λ _ a))) (h : ρ.map (x.comp (algebraMap Λ _)) = .of r) (i) :
    ∃ l, IsLineMat 1 (r (frobeniusElements₂ D Q i)) l 0 0 := by
  apply WideToriPoints.exists_line <;> rw [← Det.of_poly, ← h, Det.map_poly]
  · rw [eval_one_map, (s.pivot i).root, map_zero]
  · rw [derivative_map, eval_one_map]; exact isUnit_of_dvd_unit (_root_.map_dvd _ (s.simple i)) u

theorem irreducible_isRep_of_torusMatrixAt [IsLocalRing R] [CA.IsCNL A] (u : IsUnit (x (algebraMap Λ _ a))) (h : At A Q ρ x r ℓ) :
    (Det.of r).Irreducible ∧ (tw x θ.b r).IsRep A S.S ∧ HasNoResidualInvariantsAboveP (K := D.K) A (tw x θ.b r) := by
  obtain ⟨j, _, hj⟩ := h.base
  have irr : (Det.of r).Irreducible := h.det ▸ Det.irreducible_iff.2 (Det.irreducibleAt_map.2 (s.irr (not_not.2 u)))
  exact ⟨irr, WideToriPoints.isRep_tw j hj s.room.good (WideToriPoints.isRep_of j hj h.det s.det irr) _, WideToriPoints.localInv_twist_eq_bot j hj h.det _⟩

theorem exists_at [IsLocalRing R] (u : IsUnit (x (algebraMap Λ _ a))) : ∃ (_ : Algebra (Iwasawa Λ (Torus D.K.toSubgroup S.S)) R) (r ℓ : _),
    At (Iwasawa Λ (Torus D.K.toSubgroup S.S)) Q ρ x r ℓ ∧ ∀ b : Iwasawa Λ (Torus D.K.toSubgroup S.S), algebraMap _ R b = x (algebraMap _ _ b) := by
  let alg := (x.comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  obtain ⟨i⟩ := s.ne
  obtain ⟨r, -, h, -⟩ := s.det.exists_rep (x := x) s.room.good (.id _) (fun _ => rfl) (s.irr (not_not.2 u)) (s.pivot i).root
    (isUnit_of_dvd_unit (_root_.map_dvd (x.comp (algebraMap Λ _)) (s.simple i)) u)
  choose ℓ hℓ using s.lines u h
  exact ⟨alg, r, ℓ, ⟨⟨.id _, isLocalHom_id _, fun _ => rfl⟩, h, hℓ⟩, fun _ => rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem through (h : thru Λ S (.range (frobeniusElements₂ D Q)) ≤ RingHom.ker x) : θ.Through x Q :=
  ⟨s.toIsNew, s.room.good, s.good, s.root, s.branch, fun i => thru_le.1 h _ ⟨i, rfl⟩⟩

theorem exists_chart [IsLocalRing O] {y : 𝔸 D.B Λ S →+* O} (u : IsUnit (y (algebraMap Λ _ a))) (t : θ.Through y Q) :
    ∃ N : Matrix (PluckerIndex D.K (ZMod p)) (Finset ι) O, ∀ {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [IsLocalRing R] [Algebra A R] (f : O →+* R) {x r ℓ},
      f.comp y = x → At A Q ρ x r ℓ → IsCone (N.map f) (forms (K := D.K) A (tw x θ.b r) S.S Q ℓ) := by
  obtain ⟨_, r₀, ℓ₀, h₀, e⟩ := s.exists_at u
  obtain ⟨-, rep, edgy⟩ := s.irreducible_isRep_of_torusMatrixAt u h₀
  obtain ⟨v, hv, -⟩ := s.room.ram
  obtain ⟨N, hN⟩ := exists_cone (K := D.K) (ℓ := ℓ₀) ⟨by have := D.seven_le; omega, D.E.complex.mono D.K_le_E, S.level, v, hv.1, hv.2 ∘ .inl⟩ s.toIsNew rep
    (fun i => by rw [tw_eq (s.branch i) (t.through i)]; exact h₀.line i) edgy
  refine ⟨N, @fun A R _ _ _ _ _ f x r ℓ ex h => ?_⟩
  subst ex
  have h₁ : At A Q ρ (f.comp y) (r₀.map f) fun i => f ∘ ℓ₀ i := ⟨h.base, det_comp h₀.det f, fun i => by simpa using (h₀.line i).map f⟩
  obtain ⟨irr, -, edgy⟩ := s.irreducible_isRep_of_torusMatrixAt (x := f.comp y) (u.map f) h₁
  obtain ⟨P, hP, c⟩ := irr.conj (r' := r) fun g => by rw [← Det.trace_of, ← h.det, h₁.det, Det.trace_of]
  obtain ⟨j, _, hj⟩ := h.base
  have l {r ℓ} (h : At A Q ρ (f.comp y) r ℓ) (i) : IsLineMat 1 (tw (f.comp y) θ.b r (frobeniusElements₂ D Q i)) (ℓ i) 0 0 := by
    rw [tw_eq (x := f.comp y) (s.branch i) ((congrArg (Units.map f.toMonoidHom) (t.through i)).trans (map_one _))]; exact h.line i
  rw [Vec.forms_conj (K := D.K) S.level hP (fun g => by simp only [tw, MatRep.twist_apply, smul_mul_assoc, mul_smul_comm, c]) (l h₁) (l h)]
  rw [tw_comp] at edgy ⊢
  exact hN A R j f (fun b => by rw [e]; exact hj b) edgy

variable [IsDomain Λ]

theorem isPrime : (thru Λ S (.range (frobeniusElements₂ D Q))).IsPrime := s.room.tame.isPrime.1

variable (hξ : RingHom.ker ξ = thru Λ S (.range (frobeniusElements₂ D Q)))
include hξ

theorem kills {H : Type} [Group H] [TopologicalSpace H] (_ : T1Space H) (F : Torus D.K.toSubgroup S.S →ₜ* H)
    (z : ∀ i, F (toTorus _ _ (frobeniusElements₂ D Q i)) = 1) (g) (e : chi ξ g = 1) : F (toTorus _ _ g) = 1 := by
  obtain ⟨_, _, x, ker, one⟩ := WideToriPoints.exists_generic (Λ := Λ) s.room.tame
  exact Subgroup.topologicalClosure_minimal (t := F.toMonoidHom.ker) _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 z))
    (isClosed_singleton.preimage F.continuous) <| (one g).1 <|
    thru_le.1 (((thru_le (x := ξ) (G := {g | chi ξ g = 1})).2 fun _ => id).trans (hξ.le.trans ker.ge)) g e

theorem off {g} (h : Off S Q g) : chi ξ g ≠ 1 := fun e => by
  obtain h | ⟨a, z, h⟩ := h
  · have := s.kills hξ (H := Multiplicative ℚ_[p]) (inferInstanceAs (T1Space ℚ_[p])) (D.B.ellOn (toTorus D.K.toSubgroup S.S))
    simp only [Base.HasEll.ellOn_apply] at this
    exact h (this (fun i => (s.pivot i).ell) g e)
  · exact h (s.kills hξ inferInstance (Torus.lift a) z g e)

theorem wide (i) : IsWide ξ (frobeniusElements₂ D Q i) where
  good := s.room.good
  ker := (hξ.trans_le (Ideal.span_mono (Set.image_mono (thru_le.1 hξ.ge)))).antisymm (thru_le.2 fun _ => id)
  ell _ := Function.mtr fun h => s.off hξ (.inl h)
  eps := by
    obtain ⟨E, hE⟩ := WideToriPoints.exists_eps S
    simpa only [hE] using s.kills hξ inferInstance E fun i => (hE _).trans (s.pivot i).eps
  dec w m := (s.room.dec w (s.toIsNew.disjoint S.level.stable · m) (.inl m)).imp fun _ => .imp_right (s.off hξ)
  ram := let ⟨v, m, g, I, o⟩ := s.room.ram; ⟨v, m, g, I, s.off hξ o⟩
  through := thru_le.1 hξ.ge _ ⟨i, rfl⟩

theorem embeds : Infinite k ∧ ∀ b ≠ 0, IsUnit (ξ (algebraMap Λ _ b)) := by
  obtain ⟨i⟩ := s.ne
  obtain ⟨-, -, g, -, h⟩ := (s.wide hξ i).ram
  exact ⟨.of_injective _ ((injective_iff_map_eq_zero (ξ.comp (at' D.B S g).toRingHom)).2 fun P => Function.mtr ((s.wide hξ i).at_ne_zero h)),
    fun b hb => by simpa only [at', aeval_C] using ((s.wide hξ i).at_ne_zero h (C_ne_zero.2 hb)).isUnit⟩

theorem exists_sound (ha : a ≠ 0) [CA.IsCNL A] [Algebra A k] {r ℓ} (h : At A Q ρ ξ r ℓ) (i) :
    ∃ r ℓ l, At A Q ρ ξ r ℓ ∧ Sound ξ (frobeniusElements₂ D Q i) θ.b A r l ∧ θ.AreLines ξ Q r ℓ := by
  obtain ⟨j, _, hj⟩ := h.base
  obtain ⟨r, l, hr, sound⟩ := (s.wide hξ i).exists_sound s.det j hj (s.irr ha) (s.pivot i).root (ne_zero_of_dvd_ne_zero ha (s.simple i)) (s.branch i)
  choose ℓ hℓ using s.lines ((s.embeds hξ).2 a ha) hr
  exact ⟨r, ℓ, l, ⟨h.base, hr, hℓ⟩, sound, s.toIsNew, s.unr, s.good, s.ell, s.root, s.branch, (s.through hξ.ge).through, hℓ⟩

end Site
end ArtinSoluble.L.Rep.PluckerCone
