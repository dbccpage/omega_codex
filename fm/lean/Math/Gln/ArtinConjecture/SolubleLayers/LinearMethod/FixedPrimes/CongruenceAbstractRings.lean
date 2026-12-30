import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedIdealMembership
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.CyclotomicQuotientRing
namespace ArtinSoluble.L.Fix.FixedPrimeCongruence
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {T W W' Λ : Type} [CommRing T] [CommRing W] [CA.IsCNL W] [PComplete p W] [CommRing W'] [CA.IsCNL W'] [PComplete p W']
  [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {n f : ℕ} {Z : Set (Place p)} {γ φ : D.GK} {S : Lev D.K}

theorem atChar_sub (j : W →+* Λ) [IsLocalHom j] {η : Ups f →* Λˣ} {x : Λ} (h : ∀ g, x ∣ η g - 1) (θ : MonoidAlgebra (𝔸 B W S) (Ups f)) :
    algebraMap _ _ x ∣ atChar S j η θ - push B S S le_rfl subset_rfl j (atChar S (.id W) 1 θ) := by
  induction θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b h k => rw [map_add, map_add, map_add, add_sub_add_comm]; exact h.add k
  | single g a =>
    rw [atChar_single, atChar_single, map_mul, push_push, push_algebraMap, MonoidHom.one_apply, Units.val_one, j.map_one]
    exact ((_root_.map_dvd _ (h g)).mul_left (push B S S le_rfl subset_rfl j a)).trans (dvd_of_eq (by rw [map_sub, mul_sub]; rfl))

theorem on_disc (j : W →+* Λ) [IsLocalHom j] {η : Ups f →* Λˣ} {x : Λ} (h : ∀ g, x ∣ η g - 1) (hx : x ∈ maximalIdeal Λ)
    {θ : MonoidAlgebra (𝔸 B W S) (Ups f)} (α : Arc B D S φ γ) (d : Disc (α.ord Λ) φ) {u} (hu : α.ord W u = 0) {H : W[X]} (h0 : H.coeff 0 = 1)
    (e : Associated (atChar S (.id W) 1 θ) (u * at' B S φ H)) :
    α.ord Λ (atChar S j η θ) ≠ ⊤ ∧ ∀ I : Ideal d.C, algebraMap _ _ x ∈ I → d.x (atChar S j η θ) ∈ I → d.x (at' B S φ (H.map j)) ∈ I := by
  refine (and_iff_right_of_imp fun k top => d.ord_poly_ne_top (P := H.map j) (fun z => ?_) ?_).2 fun I a b => ?_
  · simpa [h0] using congrArg (coeff · 0) z
  · rw [← d.v_x, d.v_top] at top ⊢; exact k _ (Ideal.mem_map_of_mem _ hx) top
  have := I.mem_of_dvd (_root_.map_dvd d.x (atChar_sub j h θ)) (by rwa [d.x.commutes])
  rw [map_sub, Submodule.sub_mem_iff_right _ b] at this
  have := I.mem_of_dvd (_root_.map_dvd d.x (_root_.map_dvd (push B S S le_rfl subset_rfl j) e.dvd)) this
  rwa [map_mul, map_mul, push_at, I.unit_mul_mem_iff_mem (by rwa [← d.v_zero, d.v_x, α.ord_push])] at this

omit [B.Over D.K.toSubgroup] [PComplete p Λ] in
theorem exists_rep [IsLocalRing T] {𝔓 : Ideal T} [𝔓.IsPrime] {ρ : Det D.GK (ZMod p) T} {r : MatRep D.GK (ZMod p) (Localization.AtPrime 𝔓)}
    (hr : r.IsRep T D.pR) (e : Det.of r = ρ.map (algebraMap _ _)) (i : T →+* Λ) [loc : IsLocalHom i] {R : Type} [CommRing R] [Algebra Λ R]
    {y : T →+* R} (ey : (algebraMap Λ R).comp i = y) (hy : ∀ a, IsUnit (y a) ↔ a ∉ 𝔓) :
    ∃ r : MatRep D.GK (ZMod p) R, r.IsRep Λ D.pR ∧ Det.of r = ρ.map y := by
  let _ := i.toAlgebra
  let _ := y.toAlgebra
  have : IsScalarTower T Λ R := .of_algebraMap_eq' ey.symm
  have : IsLocalHom (algebraMap T Λ) := loc
  have F : Localization.AtPrime 𝔓 →ₐ[T] R := IsLocalization.liftAlgHom (M := 𝔓.primeCompl) (f := Algebra.ofId T R) fun a => (hy a).2 a.2
  refine ⟨_, (hr.map F).extend Λ, (Det.map_of _ _).symm.trans ?_⟩
  rw [e, Det.map_map]; exact congrArg _ F.comp_algebraMap

omit [CA.IsCNL Λ] in
theorem localize {C : Type} [CommRing C] [Algebra Λ C] (𝔮 : Ideal C) [𝔮.IsPrime] {a b c : C}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra C R] [Module.Flat C R] [Algebra Λ R] [IsScalarTower Λ C R],
      (∀ l, IsUnit (algebraMap Λ R l) ↔ l ∉ 𝔮.comap (algebraMap Λ C)) →
      c ∈ (Ideal.span {algebraMap C R a, algebraMap C R b}).comap (algebraMap C R)) : ∃ s ∉ 𝔮, s * c ∈ Ideal.span {a, b} := by
  refine (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl (Localization.AtPrime 𝔮) _ _).1 ?_
  rw [Ideal.map_span, Set.image_pair]
  exact h (Localization.AtPrime 𝔮) fun l => IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮 (algebraMap Λ C l)

set_option maxHeartbeats 800000 in
theorem root [IsLocalRing T] (i : T →+* W) [IsLocalHom i] {ρ : Det D.GK (ZMod p) T} (C : Cyclic D D' (p ^ n) Z γ) (piv : IsPivot B D ρ γ)
    {π : D.GK →* Ups (p ^ n)} {Θ' : ∀ T : Lev D'.K, 𝔸 B W' T} {H' : Place p → W'[X]} (hΘ' : NormRel D' Θ' H' 1) {ρ' : Det D'.GK (ZMod p) W'}
    (tie : KolyvaginClassOrigin D' Θ' H' ρ' ⟨γ ^ p ^ n, C.pow_mem γ.2⟩) {b : W' →+* W} [IsLocalHom b] {H : Place p → W[X]}
    (t : Twisted D C.le π Z Θ' H' b H) (hπ : ∀ g : D.GK, (g : 𝔾 p) ∈ D'.K → π g = 1) (reg : (p : W) ∈ nonZeroDivisors W)
    (hS : D.IsGoodModulus S.S) {z : Place p} (hz : z ∈ Z) (hφ : z.IsFrob D.K φ) (hτ : ∃ τ : D.GK, (τ : 𝔾 p) ∈ z.I ∧ π τ = .ofAdd 1)
    (α : Arc B D S φ γ) {u} (seed : Associated (atChar S (.id W) 1 (t.Θ S)) (u * at' B S φ (H z))) (hu : α.ord W u = 0) (h0 : (H z).coeff 0 = 1)
    {𝔓 : Ideal T} [𝔓.IsPrime] {r : MatRep D.GK (ZMod p) (Localization.AtPrime 𝔓)} (hr : r.IsRep T D.pR) (er : Det.of r = ρ.map (algebraMap _ _))
    (hρ : ρ'.map b = (ρ.comp (Subgroup.inclusion C.le)).map i) (irr : (ρ.comp (H := D'.GK) (Subgroup.inclusion C.le)).IrreducibleAt ⊤ 𝔓)
    (simple : (derivative (ρ.poly γ)).eval 1 ∉ 𝔓) (lines : ∀ q, Like D.K (D.pR ∪ Z) S.S γ q → H q.w = (ρ.poly γ).map i)
    (sep : ((ρ.poly φ).map (algebraMap T 𝔓.ResidueField)).Separable) (res : (ρ.poly φ).map (residue T) = (1 - X) ^ p)
    {𝒪 : Type} [CommRing 𝒪] [IsLocalRing 𝒪] (o : W →+* 𝒪) (ho : ∀ a, IsUnit (o (i a)) ↔ a ∉ 𝔓) (tors : (p : 𝒪) ^ n = 0) {s : 𝒪}
    (hs : (ρ.poly φ).eval₂ (o.comp i) s = 0) : (H z).eval₂ o s = 0 := by
  obtain ⟨Λ, _, _, _, j, _, η, x, e, reg, hx, ηk, ex, rfl⟩ := exists_ring reg o tors
  have ηg (g) : (η g : Λ) = (1 + x) ^ g.toAdd.val := by simp [← ηk]
  have ζf : (η (π γ)⁻¹ : Λ) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show (π γ)⁻¹ ^ p ^ n = 1 by simpa using pow_card_eq_one (x := π γ), map_one]; rfl
  have ζ1 : (η (π γ) : Λ) * η (π γ)⁻¹ = 1 := by simp
  generalize (η (π γ)⁻¹ : Λ) = ζ at ζf ζ1
  obtain ⟨d, hd⟩ := α.disc Λ ζ n ζf
  obtain ⟨fin, mem⟩ := on_disc j (η := η) (x := x) (fun g => by simpa [ηg] using sub_one_dvd_pow_sub_one (1 + x) g.toAdd.val)
    (fun h => by simpa [ex] using h.map e) α d hu h0 seed
  rw [← eval₂_map]
  refine d.descend (α.ord_φ Λ) (P := (ρ.poly φ).map (j.comp i)) (n := p) ?_ ?_ e ex (by rwa [eval₂_map]) fun 𝔮 _ eq =>
    localize (Λ := Λ) 𝔮 fun R _ _ _ _ _ _ un => mem _ (Ideal.subset_span (.inl rfl)) ?_
  · rw [map_map, ← ResidueField.map_comp_residue, ← map_map, res]; simp
  · obtain ⟨_, _, _, _, i, f, r, P, inj, a, b⟩ := ρ.exists_rep
    rw [← b, map_map]
    have := f.domain_nontrivial
    have := inj.nontrivial
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective inj, a, ← Matrix.reverse_charpoly]
    exact (reverse_natDegree_le _).trans (by simp)
  simp only [eq, Ideal.mem_comap, notMem_maximalIdeal] at un
  obtain ⟨y, ey⟩ : ∃ y, (algebraMap Λ R).comp (j.comp i) = y := ⟨_, rfl⟩
  have hy (a) : IsUnit (y a) ↔ a ∉ 𝔓 := ey ▸ (un _).trans (ho a)
  obtain ⟨r, hr, er⟩ := exists_rep hr er (j.comp i) ey hy
  obtain ⟨χ, hχ⟩ : ∃ χ : D.GK →* Rˣ, ∀ g, (χ g : R) = algebraMap Λ R (η (π g)) :=
    ⟨(Units.map (algebraMap Λ R).toMonoidHom).comp (η.comp π), fun _ => rfl⟩
  have χ1 (g : D.GK) (h : (g : 𝔾 p) ∈ D'.K) : χ g = 1 := Units.ext (by simp [hχ, hπ g h])
  have rs : (r.twist χ).res (L := D'.K.toSubgroup) C.le = r.res C.le := MonoidHom.ext fun g => by
    rw [MatRep.pull_apply, MatRep.twist_apply, χ1 _ g.2]; simp
  have er' : Det.of (r.res (L := D'.K.toSubgroup) C.le) = (ρ.comp (Subgroup.inclusion C.le)).map y :=
    congrArg (·.comp (H := D'.GK) (Subgroup.inclusion C.le)) er
  have cp (g) : (r.twist χ g).charpolyRev = ((ρ.poly g).map y).comp (.C (algebraMap Λ R (η (π g))) * X) := by
    rw [MatRep.twist_apply, Amitsur.charpolyRev_smul, ← Det.of_poly, er, hχ]; rfl
  have rI (g : D.GK) (h : (g : 𝔾 p) ∈ z.I) : r.twist χ g = algebraMap Λ R (η (π g)) • 1 := by
    rw [MatRep.twist_apply, hχ, hr.unr g ⟨z, fun k => k.elim (C.tame z hz).2 fun k => (D.R_deep z k).1 (C.tame z hz).1, h⟩]
  have ζR := congrArg (algebraMap Λ R) ζ1
  rw [map_mul, map_one] at ζR
  have x0 : residue R (algebraMap Λ R x) = 0 := by simp [un, ex]
  obtain ⟨-, thick⟩ := exists_thick (σ := Unit) (S₀ := D.pR ∪ Z) (((isLevel_pPlaces _).union (D.R_primeSet.mono D.K_le_F)).union C.primeSet)
    S.level γ.2 piv.eps (fun _ _ => True) (by simp)
  have := Twisted.mem (R := R) (r := r.twist χ) (E := 1) (θ := atChar S j η (t.Θ S)) C piv.good hπ hΘ' tie t j η reg hS hz hφ α fin d hd
    (fun _ _ => by rw [map_one]; exact one_dvd _) (by rw [map_one, one_mul])
    (fun h => by rw [← map_natCast (algebraMap Λ R), un] at h; simpa [tors] using h.pow n)
    ((hr.mono Set.subset_union_left).twist (.of_isLocallyConstant ?_) fun g ⟨w, a, b⟩ => χ1 g (C.unr w (fun h => a (.inr h)) ⟨b, g.2⟩))
    (rs ▸ hr.res _) (by rw [rs, er', ← ey]; simp only [← Det.map_map, hρ]) ?_
    (by rw [cp]; simp [ζR, piv.root]) (by rw [cp]; simpa [derivative_comp, ζR, hy, simple] using (η _).isUnit.map (algebraMap Λ R)) thick
    (fun q h => ⟨h.1, by simp [lines q h.1, ζ1, piv.root], by simpa [lines q h.1, ζ1, ← ey] using (hy _).2 simple⟩) hx
    (hτ.imp fun τ h => ⟨h.1, by rw [rI _ h.1, h.2, ← pow_one (1 + x), ← ηk, Nat.cast_one]⟩) (fun g h => ⟨_, by rw [rI g h, ηg]⟩)
    (by rw [cp]; simpa [map_comp, ηg, x0] using (separable_iff hy).2 sep) ζf
  · rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply, at', ← aeval_algHom_apply, ← aeval_algebraMap_apply, ← eval_map_algebraMap, map_map, ey]
    rw [cp, eval_comp, eval_mul, eval_C, eval_X, ηg] at this
    generalize algebraMap d.C R (d.x (univ B Λ S φ)) = v at this ⊢
    have dv : algebraMap Λ R x ∣ algebraMap Λ R ((1 + x) ^ (π φ).toAdd.val) * v - v := by
      simpa [sub_mul] using (sub_one_dvd_pow_sub_one (1 + algebraMap Λ R x) (π φ).toAdd.val).mul_right v
    obtain ⟨c, k⟩ := dv.trans (sub_dvd_eval_sub _ _ ((ρ.poly φ).map y))
    obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 this
    exact Ideal.mem_span_pair.2 ⟨a + b * c, b, by linear_combination h - b * k⟩
  · refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun h : D.GK => ((g⁻¹ * h : D.GK) : 𝔾 p)) ⁻¹' D'.K,
      D'.K.isOpen.preimage (by fun_prop), by simp, fun h k => ?_⟩
    rw [← mul_inv_cancel_left g h, map_mul, χ1 _ k, mul_one]
  · obtain ⟨v, m, k⟩ := irr
    exact Det.Irreducible.span_eq_top (Det.irreducible_iff.2 ⟨v, m, by rwa [rs, er', Det.det_gram_map, notMem_maximalIdeal, hy]⟩)

end ArtinSoluble.L.Fix.FixedPrimeCongruence
