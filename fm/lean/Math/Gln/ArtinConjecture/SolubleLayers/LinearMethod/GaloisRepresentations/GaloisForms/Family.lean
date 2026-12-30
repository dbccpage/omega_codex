import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone.TorusMatrix
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}

structure Sys.MapsTo {Λ' : Type} [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] (θ : Sys D Λ) (f : Λ →+* Λ') [IsLocalHom f]
    (θ' : Sys D Λ') : Prop where
  Θ_eq : ∀ S : Lev D.K, D.IsGoodModulus S.S → θ'.Θ S = Fix.push D.B S S le_rfl subset_rfl f (θ.Θ S)
  H_eq : ∀ w ∉ D.pR, θ'.H w = (θ.H w).map f
  b_eq : θ'.b = θ.b

namespace Sys.MapsTo
open PluckerCone
variable {Λ' : Type} [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] {θ : Sys D Λ} {f : Λ →+* Λ'} [IsLocalHom f] {θ' : Sys D Λ'}
  (m : θ.MapsTo f θ') {Q : ι → Marked p}
include m

theorem isKur (hS : D.IsGoodModulus S.S) {x : 𝔸 D.B Λ' S →+* R} {d} (h : θ.IsKurihara₂ (x.comp (Fix.push D.B S S le_rfl subset_rfl f)) Q d) :
    θ'.IsKurihara₂ x Q d := fun T le hT mem => by
  have e : Fix.push D.B S S le_rfl subset_rfl f (θ.eul S (T.S \ (S.S ∪ primes D.K Q))) = θ'.eul S (T.S \ (S.S ∪ primes D.K Q)) :=
    (MonoidHom.map_finprod_mem _ (Fix.push D.B S S le_rfl subset_rfl f).toMonoidHom
      (System.finite_out (T.level.toIsPrimeSet.diff (S.level.union (isPrimeSet_primes _ Q)).stable))).trans <| finprod_mem_congr rfl fun v hv =>
      (Fix.push_at _ _ _ _ _).trans <| congrArg (at' D.B S _) <| by
        rw [m.H_eq _ fun h => hv.2 (.inl (Set.union_subset hS.pPlaces_subset hS.R_subset h)), Polynomial.map_comp,
          Polynomial.map_mul, map_C, map_X, D.map_branch f, m.b_eq]
  have := (h T le hT mem).push (Fix.push D.B T T le_rfl subset_rfl f) (x.comp (lower D.B le)) fun y => congrArg x <| by
    rw [Fix.lower, Fix.lower, Fix.push_push, Fix.push_push]; rfl
  simpa only [m.Θ_eq T hT, map_sub, map_one, Fix.push_univ, RingHom.comp_apply, e] using this

theorem isDet {ρ} (h : IsDet (D := D) ρ θ.H) : IsDet (ρ.map f) θ'.H := by
  let _ := f.toAlgebra
  refine ⟨fun i => ?_, fun g hg k => congrArg (Polynomial.map f) (h.unr g hg k), fun w n g d φ hφ l => ?_⟩
  · simp only [Det.map_poly, coeff_map]
    exact ((h.cont i).algebraMap Λ').extend (by simp only [ringJacobson_eq_maximalIdeal]; exact fun a => map_nonunit f a)
  · rw [m.H_eq w (not_or_intro g.1 n), Det.map_poly, h.frob w n g d φ hφ l]

omit [Fintype ι] [DecidableEq ι] in
theorem site {ρ a} (s : Site S Q θ ρ a) : Site S Q θ' (ρ.map f) (f a) :=
  { s with
    det := m.isDet s.det
    root := fun i => by rw [m.H_eq _ (not_or_intro (s.good i).1 (s.not_mem i <| s.room.good.R_subset ·)), eval_one_map, s.root, map_zero]
    branch := fun i => Units.ext (by rw [m.b_eq, ← D.map_branch f, s.branch]; exact f.map_one)
    gram := s.gram.imp fun e h => by rw [Det.det_gram_map]; exact _root_.map_dvd f h
    simple := fun i => by rw [Det.map_poly, derivative_map, eval_one_map]; exact _root_.map_dvd f (s.simple i) }
end Sys.MapsTo

open PluckerCone in
theorem Sys.genericKuriharaRelation_of_slices [IsDomain Λ] {θ : Sys D Λ} {ρ} (hρ : IsDet ρ θ.H)
    (h : ∀ a : Λ, a ≠ 0 → ∃ (Λ' : Type) (_ : CommRing Λ') (_ : CA.IsCNL Λ') (_ : PComplete p Λ') (_ : IsDomain Λ')
      (f : Λ →+* Λ') (_ : IsLocalHom f) (θ' : Sys D Λ'), f a ≠ 0 ∧ θ.MapsTo f θ' ∧ θ'.GenericKuriharaRelation₂ (ρ.map f)) : θ.TorusGaloisFormMatrix ρ := by
  intro S ι k A _ _ _ _ _ _ Q a ξ r ℓ d s ha hξ frac hr big hd
  by_contra no
  obtain ⟨_, u⟩ := s.embeds hξ
  obtain ⟨N, hN⟩ := s.exists_chart (u a ha) (s.through hξ.ge)
  obtain ⟨P, z, hz, Pd, PF⟩ := (hN (.id k) ξ.id_comp hr).exists_poly big (Polar.half_pos (D.E.complex.mono D.K_le_E)) frac no
  choose Λ' _ _ _ _ f _ θ' ne m tie using fun b : {b : Λ // b ≠ 0} => h _ (mul_ne_zero ha b.2)
  simp only [map_mul, mul_ne_zero_iff] at ne
  obtain ⟨b, hb⟩ : ∃ b, Fix.push D.B S S le_rfl subset_rfl (f b) z ∉ thru _ S (.range (frobeniusElements₂ D Q)) := by
    obtain ⟨ε, h, -, -, ker⟩ := WideToriPoints.exists_endo s.room.tame
    have e (b) : Fix.push D.B S S le_rfl subset_rfl (f b) = (S.edge D.B).spec (f b) := by
      have k {φ} (h : (S.edge D.B).IsHom (S.edge D.B) φ) (e : φ = .id _) : ArtinSoluble.L.Edge.map h (f b) = (S.edge D.B).spec (f b) := by subst e; rfl
      exact k _ (ContinuousMonoidHom.ext (toTorus_surjective.forall.2 (Fix.torus_map _ _)))
    simp only [e]
    exact not_forall.1 fun m => hz <| hξ.ge <| (ker Λ).le <| (S.edge D.B).eq_zero_of_spec f (fun b e => by_contra fun n => (ne ⟨b, n⟩).2 (e _))
      fun b => (ArtinSoluble.L.Edge.spec_map (f b) h z).trans ((ker (Λ' b)).ge (m b))
  have s' := (m b).site s
  obtain ⟨k', _, x, hx, -⟩ := exists_frac s'.isPrime
  have u' := (s'.embeds hx).2 _ (ne b).1
  obtain ⟨O, _, _, y, g, π, hg, _, rfl, e⟩ := exists_local ξ (x.comp (Fix.push D.B S S le_rfl subset_rfl (f b)))
    (by rw [hξ, thru_le, chi_push]; exact thru_le.1 hx.ge)
  have t := s.through (hξ.ge.trans (RingHom.ker_comp_of_injective y hg).le)
  obtain ⟨N, hN⟩ := s.exists_chart (isUnit_of_map_unit π _ (by rwa [← RingHom.comp_apply, e, RingHom.comp_apply, Fix.push_algebraMap])) t
  obtain ⟨d, hd'⟩ := t.exists_isKur
  obtain rfl := (s.through hξ.ge).unique hd (hd'.map g)
  obtain ⟨_, r', ℓ', h', -⟩ := s'.exists_at u'
  obtain ⟨i⟩ := s.ne
  obtain ⟨r', ℓ', l, h', sound, L⟩ := s'.exists_sound hx (ne b).1 h' i
  obtain ⟨d', kurihara₂, -, mem⟩ := (tie b).tie_of_genericKuriharaRelation s'.det _ (s'.pivot i) S _ k' x r' l h'.det sound ι Q ℓ' L
  obtain rfl := (s'.through hx.ge).unique kurihara₂ ((m b).isKur s.room.good (e ▸ hd'.map π))
  rw [← tw_push (T := S) subset_rfl (f b), (m b).b_eq, (hN π e (h'.push subset_rfl)).eq] at mem
  obtain ⟨c, hc⟩ := mem (.inl (Field.toIsField _))
  simp only [(hN g rfl hr).eq, Set.forall_mem_range, ← MvPolynomial.eval₂_map] at PF Pd
  have := vanish hg π PF c
  rw [show Matrix.vecMul _ _ = _ from hc, ← MvPolynomial.eval₂_comp, hg ((MvPolynomial.eval₂_comp ..).trans Pd), ← RingHom.comp_apply, e] at this
  exact hb (hx.le this)

end ArtinSoluble.L.Rep
