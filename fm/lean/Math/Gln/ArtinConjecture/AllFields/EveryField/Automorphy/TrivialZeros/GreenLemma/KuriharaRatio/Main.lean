import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio.Specialisation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio.Derivatives
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.KuriharaRatioDerivatives
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ MC.GreenLemmaOverField MC.GreenLemmaOverField.KuriharaRatioStationary
open MC (𝕆 𝔸 evAt Xi)
open scoped Matrix MC MC.Det
variable {p n : ℕ} [Fact p.Prime] {O B Λ X : Type} [CommRing O] [IsScal p O] {D : Setting p} {S T : D.K.Lev} {k : Kind O D} {τ : Line k S}
  [CommRing B] [IsCNL B] [PComplete p B] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing X] {y Y : MatRep D.K.G (Fin (n + 1)) B} {ρ : MatRep D.K.G (Fin (n + 1)) Λ}
  {f : Λ →+* 𝕆 B} {c : MC.Conds D.B D.K (Fin (n + 1)) (𝕆 B)} {t : Bool} {j : L.Blk.Unr p →+* B}

variable (t j) in
theorem at_Xi (h : MC.Small T y) {ψ : T.LevelClassGroup →* Bˣ} (s : IsResiduallyTrivial₂ ψ) : ∃ c : MC.Conds D.B D.K _ _, letI ρ := MC.universalTwist D.K.ε T.toCl.toMonoidHom y
    Xi D.B t j y T = MC.xi (MC.inc B _) ρ T c ∧ MC.IsCycles (MC.inc B _) ρ c ∧
    At t j (y.twist (ψ.comp T.toCl.toMonoidHom)) ρ ((evAt ψ).comp (MC.inc B _)) (c.map (evAt ψ)) :=
  have pos := (MC.Det.good D.B t j h).glob h
  ⟨_, by rw [Xi], fun v => (pos v).cycle, at_twist_utw h T.toCl s _ pos⟩

variable {Ψ : τ.T'.LevelClassGroup →* Bˣ} (hT : τ.T = T) (h : MC.Small T y) (s : IsResiduallyTrivial₂ Ψ) (eY : y.twist (Ψ.comp τ.T'.toCl.toMonoidHom) = Y) (rep : ρ.IsRep Λ T.set) (sp : At t j Y ρ f c)
include hT h s eY rep sp

theorem dvd_der {ψ : T.LevelClassGroup →* Bˣ} (eψ : ∀ g, Ψ (τ.T'.toCl g) = ψ (T.toCl g)) {lam : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (el : ∀ g, τ.lam (τ.T'.toCl g) = lam (T.toCl g))
    (det : (1 - Y (frob τ.q.1)).det = 0) : evAt Ψ (Xi D.B t j y τ.T') = 0 ∧ MC.xi f ρ T c ∣ der τ.lam Ψ (Xi D.B t j y τ.T') := by
  subst hT
  have s' : IsResiduallyTrivial₂ ψ := (toCl_surjective _ _).forall.2 fun g => eψ g ▸ s _
  rw [show Ψ.comp τ.T'.toCl.toMonoidHom = ψ.comp τ.T.toCl.toMonoidHom from MonoidHom.ext eψ] at eY
  have push (θ : 𝔸 B τ.T'.LevelClassGroup) {F : τ.T.LevelClassGroup → B} (c : IsCont B F) (F' : τ.T'.LevelClassGroup → B) (e : ∀ g, F' (τ.T'.toCl g) = F (τ.T.toCl g)) :
      GenericTwists.int θ (fun g => algebraMap B _ (F' g)) = GenericTwists.int (MC.down τ.le'.le θ) fun g => algebraMap B _ (F g) := by
    refine .trans ?_ (int_push (GenericTwists.isCont_𝕆 c) (Cl.map le_rfl τ.le'.le : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) θ).symm
    exact congrArg _ (funext ((toCl_surjective _ _).forall.2 fun g => congrArg _ ((e g).trans (congrArg F (TrivialZeroProductFormula.low_toCl τ g).symm))))
  have z : evAt ψ (MC.euler y τ.T τ.T') = 0 := by
    rw [TrivialZeroProductFormula.euler_eq, ← (algebraMap B (𝕆 B)).map_zero, ← det, RingHom.map_det, RingHom.map_det, map_sub, map_sub, map_one, map_one, ← eY]
    exact congrArg (fun M : Mat n (𝕆 B) => (1 - M).det) (Matrix.ext fun a b => s'.ev_of _ (y _ a b))
  obtain ⟨u, -, e⟩ := MC.Xi_down D.B t j h τ.le'.le
  rw [← s.ev, push _ (GenericTwists.isCont_small s') _ fun g => by rw [eψ], s'.ev, der, push _ (s'.cont lam) _ fun g => by rw [fn, fn, eψ, el], ← der, e, s'.der_mul]
  simp only [map_mul, z, zero_mul, add_zero, true_and]
  obtain ⟨c', e, -, sp'⟩ := at_Xi t j h s'
  rw [e, MC.map_xi]
  rw [eY] at sp'
  exact ((Spc.dvd sp sp' rep h.isRep_universalTwist₂ h.tame).mul_left _).mul_left _

theorem der_eq (hY : ∀ g ∈ inertiaOff D.K.G T.set, Y g = 1) (J : 𝕆 B →+* X) {e ℓ e' w} (eig : Eig ((Y (frob τ.q.1)).map (J.comp (algebraMap B _))) e ℓ) (gr : IsGreen ρ T τ.q.1 f c e' w)
    {a : X} (he : J ∘ e' = a • e) : letI ξ (g) := J (algebraMap B _ (padicIntHom p B (τ.ξ (τ.T'.toCl g)).toAdd))
    ℓ ⬝ᵥ e * a * J (der τ.ξ Ψ (Xi D.B t j y τ.T')) = (ξ (frob τ.q.1) * (ℓ ⬝ᵥ e * a) - ξ (tau τ.q.1) * ℓ ⬝ᵥ J ∘ w) * J (der τ.lam Ψ (Xi D.B t j y τ.T')) := by
  subst hT
  replace h := h.mono τ.le'.le
  obtain ⟨c', eq, cyc, sp'⟩ := at_Xi t j h s
  have ad := eq_add τ.le'.le τ.new
  obtain ⟨m, out⟩ := TrivialZeroProductFormula.q_mem τ
  have deep : Deep τ.q.1 := τ.le'.deep _ (τ.T'.mem_primes.1 m) (mt τ.T.mem_primes.2 out)
  rw [eY] at sp'
  replace gr := (Spc.green sp sp' (rep.mono Set.subset_union_left) (h.isRep_universalTwist₂.mono ad.le) gr).map J
  rw [he, MC.Det.conds_map, ← RingHom.comp_assoc] at gr
  rw [eq]
  refine slopes h.isRep_universalTwist₂ ad deep out cyc _ (fun (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) θ => J (der ξ Ψ θ)) (fun _ _ _ => by rw [s.der_add, map_add])
    (fun _ _ _ => by rw [s.der_mul, map_add, map_mul, map_mul]; rfl) (fun ξ g => J (algebraMap B _ (padicIntHom p B (ξ (τ.T'.toCl g)).toAdd)))
    (fun g => (Y g).map (J.comp (algebraMap B _))) (fun g ε a b => ?_) ?_ eig gr τ.ξ τ.lam ?_ (by simp only [τ.lam_frob, map_one])
  · have : MC.inc B _ (MC.universalTwist D.K.ε τ.T'.toCl.toMonoidHom y g a b) = Iwasawa.of _ (τ.T'.toCl g) * algebraMap B _ (y g a b) :=
      congrFun₂ (TrivialZeroProductFormula.inc_mapMatrix_utw D.K.ε τ.T'.toCl.toMonoidHom y ε) a b
    simp only [this, RingHom.comp_apply, s.ev_of, s.der_of, ← eY]
    exact ⟨rfl, fun _ => J.map_mul _ _⟩
  · rw [hY _ ⟨_, mt τ.T.mem_primes.2 out, deep.marked.isTau.1.1⟩]; exact (RingHom.mapMatrix _).map_one
  · simp only [τ.tame.unr _ rfl (tau τ.q.1) deep.marked.isTau.1.1, toAdd_one, map_zero]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.KuriharaRatioDerivatives
