import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.TripleProductPoles
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.ZetaDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.GeneralPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {b : Frame F}

theorem CharacterJet.isJet_of_map {R k : Type} [CommRing R] [CommRing k] (hS : S.Full) {φ : R →+* k} (inj : Function.Injective φ) {v : S.primes} {m m'}
    (h : IsJet v m') (e : ∀ f, CharacterJet.Fn S f → φ (m f) = m' f) : IsJet v m := by
  have σ := Fn.hom S.σ_mem
  have U (a : S.U) := Fn.hom (kummer_mem_homs hS a.2)
  have U₀ (a : S.U₀) := Fn.hom (kummer_mem_homs hS a.2.1)
  have z {f} (a : Fn S f) (b : m' f = 0) : m f = 0 := inj (by rw [e f a, b, map_zero])
  refine ⟨z .one h.zero, fun η a => z (.hom a) (h.one η a), z (σ.mul σ) h.two, h.indep.imp fun a => .imp fun τ => .imp_right fun n => ne_zero_of_map (f := φ) ?_,
    fun n η u g a b => (h.hilbert n η u g a b).imp fun τ => .imp_right fun n => ne_zero_of_map (f := φ) ?_⟩
  · refine ((φ.map_det _).trans (congrArg _ (Matrix.ext fun i l => ?_))).trans_ne n
    exact e _ ((U₀ _).mul (by fin_cases l; exacts [σ, U₀ a, σ.mul σ]))
  · simpa only [map_sum, map_mul, map_sub, e _ ((U₀ _).mul σ), e _ ((U₀ _).mul (U _)), e _ ((U₀ _).mul (U₀ _))] using n

open CharacterJet in
theorem CharacterJet.at_level {z : Point (Y n b S)} [CharP z.k p] (h0 : I0 n b S ≤ z.ker) {α : Root F n} {X : Dat F z.k} (hv : X.v = α.v)
    (hℓ : ⇑X.ℓ = z.pt.ratio α.k α.i) {T : F.Lev} (l : S ≤ T) (H : Coll T (Y n b S) X) :
    (∀ᶠ U in big F, T ≤ U → (∀ w ∈ U, w ∉ T → ∃ g : F.G, ↑g ∈ w.D ∧ X.ℓ g ≠ 1) → Moves U (Y n b S) X) ∧ (Moves T (Y n b S) X →
      IsJet ⟨α.v, α.wild.mem T⟩ fun f => Ideal.Quotient.mk ((z.at l).characterRatioPrimes α.j.castSucc α.j.succ) (T.zetaDifferential f)) := by
  obtain ⟨D, d1, d2⟩ := CharacterJet.exists_der T z.k
  have := (Gap.ratio_spec b S α.j.castSucc α.j.succ).1
  have : IsLocalHom (BaseChange₃.down l) := ⟨fun a u => (Iwasawa.isUnit_iff a).2 (by simpa [BaseChange₃.down] using u.map (Iwasawa.aug _ _))⟩
  have : IsLocalHom (algebraMap (Y n b S) (Y0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  let x : Pt ℤ_[p] T.LevelClassGroup _ := (Y0.ratio b S α.j.castSucc α.j.succ).comp (BaseChange₃.down l)
  obtain ⟨s, s0, W, w, hw⟩ := H.two_zeta (Y0.p_eq n b S) ⟨Gap.val h0, fun _ => rfl⟩ x (RingHom.isLocalHom_comp _ _) (fun g => by
    have : BaseChange₃.down l (Iwasawa.of _ (T.toCl g)) = Iwasawa.of _ (S.toCl g) := by 
      refine (Iwasawa.push_of (Fld.Lev.lower l) _).trans (congrArg _ ?_)
      simpa only [cl_of_mem g.2] using Cl.map_cl (S := S.set) (T := T.set) le_rfl l g.2
    rw [RingHom.comp_apply, this, hv, hℓ, Root.i, Root.k]
    exact (Gap.val_ratio h0 g).trans (by split_ifs <;> simp [GPt.ratio, mul_comm])) fun ξ m => ⟨homs_cont m, d1 ξ m⟩
  obtain ⟨a, ω⟩ := W.omega H
  obtain ⟨_, _, _, b1, b2⟩ := W.exists_b H ω
  obtain ⟨c, hc⟩ := W.exists_c H ω
  refine ⟨H.moves_of b1 b2 hc, fun mv => ?_⟩
  have J := W.isJet H mv (w.isUnit.map _).ne_zero (inv_ne_zero s0) (M := T.der)
    (fun μ => by simp only [Fld.Lev.der, Pi.one_apply, ZMod.val_one, Nat.cast_one]; exact measureIntegral_one μ)
    fun η m f h μ => (d2 η m f h μ).trans ((eq_inv_mul_iff_mul_eq₀ s0).2 (moment_smul_left _ h.val.continuous s).symm)
  simp only [hv, hw] at J
  rw [show (z.at l).characterRatioPrimes α.j.castSucc α.j.succ = RingHom.ker (x.map (Gap.val h0)) from (spots_at h0 l _ _).trans (Ideal.ext fun _ => Gap.mem_specialFibrePrime_iff_val h0)]
  exact isJet_of_map H.full (RingHom.kerLift_injective _) J fun f h => (RingHom.kerLift_mk _ _).trans (Fld.Lev.apply_zetaMul h.val _)

theorem play_jet {α : Root F n} (clean : RootClean b S α) (std : b.ψ = 0) {z : Point (Y n b S)} (hz : z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S) :
    ∀ᶠ T in z.play, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T →
      IsJet ⟨α.v, α.wild.mem T⟩ fun f => Ideal.Quotient.mk ((z.at l).characterRatioPrimes α.j.castSucc α.j.succ) (T.zetaDifferential f) := by
  have h0 : I0 n b S ≤ z.ker := hz ▸ le_sup_right
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using h0 p_mem_I0)
  obtain ⟨X, hv, hℓ, H⟩ := CharacterJet.exists_coll clean hz
  filter_upwards [z.play_le H.deep (CharacterJet.at_level h0 hv hℓ le_rfl H).1] with T mv l s
  have sp (w) (a : w ∈ T) (c : w ∉ S) : ∃ g : F.G, ↑g ∈ w.D ∧ X.ℓ g ≠ 1 := by
    by_contra! e
    refine s.spares h0 (GaloisCoincidences.root_ne α).symm w a c fun g m => (Gap.mem_specialFibrePrime_iff_val h0).2 ?_
    rw [map_sub, map_sub, Gap.val_ratio, ← hℓ, e g m, map_one, map_one, sub_self]
  exact (CharacterJet.at_level h0 hv hℓ l (H.mono l (s.isDeep H.deep) sp)).2 (mv l sp)

end ArtinAllFields.EisensteinContinuation₃.WildCollision
