import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KidaFormulaArc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LocalIdealMembership
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ThickClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FirstKuriharaNumber
namespace ArtinSoluble.L.Fix
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]
  {f : ℕ} {Z : Set (Place p)} {γ : D.GK}

theorem univ_congr {S : Lev D.K} {g g' : D.GK} (h : cl D.K S.S g = cl D.K S.S g') : univ B Λ S g = univ B Λ S g' := by
  rw [cl_coe, cl_coe] at h
  exact congrArg (fun x => (S.edge B).univ Λ (Torus.ofCl _ _ x)) h

theorem chi_unr {S : Lev D.K} (x : 𝔸 B Λ S →+* R) {w : Place p} (hw : w ∉ S.S) {g : D.GK} (hg : (g : 𝔾 p) ∈ w.I) : chi x g = 1 := by
  rw [chi, MonoidHom.comp_apply, univ_congr (g' := 1) (by rw [cl_eq_one_of_mem_I hw hg, cl_coe, map_one]), map_one, map_one]

theorem chi_cont {S : Lev D.K} (x : 𝔸 B Λ S →+* R) [Algebra (Iwasawa Λ (Torus D.K.toSubgroup S.S)) R]
    (h : ∀ a : Iwasawa Λ (Torus D.K.toSubgroup S.S), x (algebraMap _ _ a) = algebraMap _ _ a) :
    IsCont (Iwasawa Λ (Torus D.K.toSubgroup S.S)) fun g => (chi x g : R) := by
  have := (isCont_char_iff (χ := Iwasawa.univChar Λ (Torus D.K.toSubgroup S.S))).2 fun n => by
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar (Torus D.K.toSubgroup S.S) (maximalIdeal Λ) (PComplete.mem_maximalIdeal p Λ) n
    rw [Iwasawa.maximalIdeal_eq]
    exact Filter.mem_of_superset U.mem_nhds_one hU
  exact ((this.algebraMap R).comp (toTorus _ _).continuous).congr fun g => (h _).symm

set_option maxHeartbeats 800000 in
theorem Twisted.mem {Λ₀ : Type} [CommRing Λ₀] [CA.IsCNL Λ₀] [PComplete p Λ₀] (C : Cyclic D D' f Z γ) (hγ : D.IsNontrivialInGamma γ)
    {π : D.GK →* Ups f} (hπ : ∀ g : D.GK, (g : 𝔾 p) ∈ D'.K → π g = 1)
    {Θ' : ∀ T : Lev D'.K, 𝔸 B Λ' T} {H' : Place p → Λ'[X]} (hΘ' : NormRel D' Θ' H' 1) {ρ' : Det D'.GK (ZMod p) Λ'}
    (tie : KolyvaginClassOrigin D' Θ' H' ρ' ⟨γ ^ f, C.pow_mem γ.2⟩) {b : Λ' →+* Λ₀} [IsLocalHom b] {H : Place p → Λ₀[X]}
    (t : Twisted D C.le π Z Θ' H' b H) (j : Λ₀ →+* Λ) [IsLocalHom j] (η : Ups f →* Λˣ) (hp : (p : Λ) ∈ nonZeroDivisors Λ)
    {S : Lev D.K} (hS : D.IsGoodModulus S.S) {z : Place p} (hz : z ∈ Z) {φ : D.GK} (hφ : z.IsFrob D.K φ) (α : Arc B D S φ γ)
    (hfin : α.ord Λ (atChar S j η (t.Θ S)) ≠ ⊤) (d : Disc (α.ord Λ) φ) {ζ : Λ} (hζ : d.x (univ B Λ S γ) = algebraMap Λ _ ζ)
    {E : Λ[X]} (hE : ∀ T : Lev D.K, D.IsGoodModulus T.S → at' B T φ E ∣ atChar T j η (t.Θ T))
    {θ : 𝔸 B Λ S} (hθ : atChar S j η (t.Θ S) = at' B S φ E * θ)
    [IsLocalRing R] [Algebra d.C R] [Module.Flat d.C R] [Algebra Λ R] [IsScalarTower Λ d.C R] (hpR : ¬ IsUnit (p : R))
    {r : MatRep D.GK (ZMod p) R} (hr : r.IsRep Λ (D.pR ∪ Z)) (hr' : (r.res (L := D'.K.toSubgroup) C.le).IsRep Λ D.pR)
    (hρ : ρ'.map ((algebraMap Λ R).comp (j.comp b)) = .of (r.res (L := D'.K.toSubgroup) C.le))
    (hirr : Submodule.span R (Set.range (r.res (L := D'.K.toSubgroup) C.le)) = ⊤)
    (hroot : (r γ).charpolyRev.eval (algebraMap Λ R ζ) = 0)
    (hsimple : IsUnit ((derivative (r γ).charpolyRev).eval (algebraMap Λ R ζ)))
    {𝒞 : Set (Marked p)} (thick : Thick D.K (ramKer D.K (D.pR ∪ Z)) 𝒞)
    (h𝒞 : ∀ q ∈ 𝒞, Like D.K (D.pR ∪ Z) S.S γ q ∧ ((H q.w).map j).eval (η (π γ) * ζ) = 0 ∧
      IsUnit (algebraMap Λ R ((derivative ((H q.w).map j)).eval (η (π γ) * ζ))))
    {X₀ : Λ} (hX : X₀ ∈ nonZeroDivisors Λ) (hτ : ∃ τ : D.GK, (τ : 𝔾 p) ∈ z.I ∧ r τ = algebraMap Λ R (1 + X₀) • 1)
    (hI : ∀ g : D.GK, (g : 𝔾 p) ∈ z.I → ∃ n : ℕ, r g = algebraMap Λ R ((1 + X₀) ^ n) • 1)
    (hsep : ((r φ).charpolyRev.map (residue R)).Separable)
    (hζf : ζ ^ f = 1) :
    algebraMap d.C R (d.x θ) ∈
      Ideal.span {algebraMap Λ R X₀, (r φ).charpolyRev.eval (algebraMap d.C R (d.x (univ B Λ S φ)))} := by
  obtain ⟨m, hm⟩ := C.pow
  have : NeZero f := hm ▸ inferInstance
  obtain ⟨x, ex⟩ : ∃ x : 𝔸 B Λ S →+* R, ∀ a, algebraMap d.C R (d.x a) = x a := ⟨(algebraMap _ R).comp d.x.toRingHom, fun _ => rfl⟩
  rw [ex, ex]
  have xa (a : Λ) : x (algebraMap _ _ a) = algebraMap _ _ a := by rw [← ex, d.x.commutes, ← IsScalarTower.algebraMap_apply]
  have xP (g P) : x (at' B S g P) = aeval (chi x g : R) P := (aeval_algHom_apply (AlgHom.mk x xa) _ _).symm
  have xγ : (chi x γ : R) = algebraMap _ _ ζ := (ex _).symm.trans (by rw [hζ, ← IsScalarTower.algebraMap_apply])
  have regI {a} (ha : α.ord Λ a ≠ ⊤) (l : Λ) {y : R} (h : algebraMap Λ R l ∣ x a * y) : algebraMap Λ R l ∣ y := by
    have := d.regular (c := d.x a) (by rwa [d.v_x]) (.span {l}) (y := y)
    simp only [← IsScalarTower.algebraMap_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ex] at this
    exact this h
  have reg {a} (ha : α.ord Λ a ≠ ⊤) : x a ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_left.2 fun y hy => by
    simpa using regI ha 0 (y := y) (by simp [hy])
  have regΛ {l : Λ} (hl : l ∈ nonZeroDivisors Λ) : algebraMap Λ R l ∈ nonZeroDivisors R := by
    have : Module.Flat Λ d.C := RingHom.flat_algebraMap_iff.1 <|
      (d.x.comp (at' B S φ)).comp_algebraMap ▸ (RingHom.flat_algebraMap_iff.2 inferInstance).comp d.flat
    have := Module.Flat.trans Λ d.C R
    exact mem_nonZeroDivisors_iff_left.2 fun y hy =>
      (Module.Flat.isSMulRegular_of_nonZeroDivisors hl).right_eq_zero_of_smul (by rwa [Algebra.smul_def])
  have un (g) (hg : α.a (toCl _ _ g) ≠ 1) (P : Λ[X]) (h : P.coeff 0 = 1) : IsUnit (x (at' B S g P)) :=
    ex _ ▸ ((d.v_zero _).1 ((d.v_x _).trans (α.ord_poly Λ g hg P h))).map _
  have gen : Generic D x := ⟨α.a, α.wide, un⟩
  have fin : α.ord Λ (down B S C.le (j.comp b) (Θ' _ * eul B H' _ Z)) ≠ ⊤ := by
    rw [α.ord_down, ← t.kida j η C.pow hS α]
    exact WithTop.mul_ne_top (ENat.coe_ne_top f) hfin
  rw [map_mul, AddValuation.map_mul] at fin
  rw [hθ, AddValuation.map_mul] at hfin
  have fin := WithTop.add_ne_top.1 fin
  let A := Iwasawa Λ (Torus D.K.toSubgroup S.S)
  have : CA.IsCNL A := ⟨⟩
  obtain ⟨_, xA⟩ : ∃ _ : Algebra A R, ∀ a : A, x (algebraMap _ _ a) = algebraMap A R a := ⟨(x.comp (algebraMap A _)).toAlgebra, fun _ => rfl⟩
  have : IsScalarTower Λ A R := .of_algebraMap_eq fun a => by rw [← xA, ← IsScalarTower.algebraMap_apply, xa]
  have sub : D.pR ⊆ S.S := Set.union_subset hS.pPlaces_subset hS.R_subset
  have st : IsStable D.K (D.pR ∪ Z) := (((isLevel_pPlaces _).union (D.R_primeSet.mono D.K_le_F)).union C.primeSet).stable
  have lev := S.level.union C.primeSet
  have odd : p ≠ 2 := by have := D.seven_le; omega
  have hW : (r.twist (chi x)).IsRep A (S.S ∪ Z) := ((hr.extend A).mono (Set.union_subset_union_left _ sub)).twist (chi_cont x xA)
    fun g ⟨w, a, b⟩ => chi_unr x (fun h => a (.inl h)) b
  have hW' : ((r.twist (chi x)).res (L := D'.K.toSubgroup) C.le).IsRep A S.S := ⟨hW.p_mem, (hW.res _).cont, fun g ⟨w, a, b⟩ => by
    rw [MatRep.pull_apply, MatRep.twist_apply, chi_unr x a b, Units.val_one, one_smul]
    exact hr'.unr g ⟨w, fun h => a (sub h), b⟩⟩
  have SZ {w} (hw : w ∈ Z) : w ∉ S.S := fun h => (hS.deep w h (C.tame w hw).2).1 (C.tame w hw).1
  obtain ⟨v, hv, g₀, gI, ga⟩ := α.wide.ram
  have vZ : v ∉ D.pR ∪ Z := fun h => h.elim hv.2 (SZ · hv.1)
  have hc : r.twist (chi x) g₀ = (chi x g₀ : R) • 1 := by rw [MatRep.twist_apply, hr.unr _ ⟨v, vZ, gI⟩]
  have hinf (n) (hn : 0 < n) : IsUnit ((chi x g₀ : R) ^ n - 1) := by
    have := (un g₀ ga (1 - X ^ n) (by simp [hn.ne])).neg
    rwa [xP, aeval_sub, aeval_one, aeval_X_pow, neg_sub] at this
  have hu : IsUnit ((chi x g₀ : R) - 1) := by simpa using hinf 1 one_pos
  obtain ⟨ℓ, hℓ⟩ := line_of_simple (M := r.twist (chi x) γ) (by rw [← xγ] at hroot; simpa [Amitsur.charpolyRev_smul] using hroot)
    (by rw [← xγ] at hsimple; simpa [Amitsur.charpolyRev_smul, derivative_comp] using hsimple)
  have kerK : ramKer D.K (D.pR ∪ Z) ≤ D'.K := (ramKer_le_iff st D'.K.isClosed).2 fun w hw => C.unr w fun h => hw (.inr h)
  have same {M : Type} [Monoid M] (ψ : D.GK →* M) (h : ∀ g : D.GK, (g : 𝔾 p) ∈ ramKer D.K (D.pR ∪ Z) → ψ g = 1) {q} (hq : q ∈ 𝒞) :
      ψ (inK D.K q.φ) = ψ γ := by
    rw [← mul_inv_cancel_left γ (inK _ _), map_mul, h (_ * _) (by simpa [coe_φ (h𝒞 q hq).1.deep] using (h𝒞 q hq).1.frob), mul_one]
  have χq {q} (hq : q ∈ 𝒞) : chi x (inK D.K q.φ) = chi x γ :=
    congrArg (Units.map x.toMonoidHom) (univ_congr (by rw [coe_φ (h𝒞 q hq).1.deep, (h𝒞 q hq).1.cl]))
  have Wq {q} (hq : q ∈ 𝒞) : r.twist (chi x) (inK D.K q.φ) = r.twist (chi x) γ := by
    rw [MatRep.twist_apply, χq hq, same r (fun g hg => hr.ramKer st hg) hq]; rfl
  have spans (U : Submodule (ResidueField R) (Matrix (ZMod p) (ZMod p) (ResidueField R)))
      (h : ∀ g, (r.res (L := D'.K.toSubgroup) C.le g).map (residue R) ∈ U) : U = ⊤ := eq_top_iff.2 fun M _ => by
    obtain ⟨M, rfl⟩ := residue_surjective.comp_left.comp_left M
    exact (Submodule.span_le (p := (U.restrictScalars R).comap (Algebra.linearMap R _).mapMatrix)).2
      (Set.range_subset_iff.2 h) (hirr.ge (Submodule.mem_top (x := Matrix.of M)))
  have gN : (g₀ : 𝔾 p) ∈ ramKer D.K (D.pR ∪ Z) := (ramKer_le_iff st (Subgroup.isClosed_topologicalClosure _)).1 le_rfl v vZ ⟨gI, g₀.2⟩
  obtain ⟨n, Q, n0, hQ, new, rig⟩ := exists_rigid (c := residue R (chi x g₀)) (ℓ := algebraMap R (ResidueField R) ∘ ℓ)
    (M := (r.twist (chi x)).base (ResidueField R) γ) odd D.K_le_E lev (hW.base (ResidueField R))
    (spans _ fun g => (Submodule.smul_mem_iff _ ((chi x (Subgroup.inclusion C.le g)).isUnit.map (residue R)).ne_zero).1
      (Submodule.subset_span ⟨Subgroup.inclusion C.le g, by ext; simp⟩))
    gN (Place.eps_eq_one_of_mem_I (fun h => hv.2 (.inl h)) gI) (by rw [MatRep.map_apply, hc]; simp [Matrix.smul_one_eq_diagonal])
    (fun n hn h => ((hinf n hn).map (residue R)).ne_zero (by rw [map_sub, map_pow, h, map_one, sub_self]))
    (by simpa using hℓ.map (residue R)) thick
    fun q hq => ⟨(h𝒞 q hq).1.deep, q.w.I_le_D.trans (h𝒞 q hq).1.le, by rw [MatRep.map_apply, Wq hq]; rfl⟩
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have hL : (r.twist (chi x)).Lined A D.E (S.S ∪ Z) _ Q fun _ => ℓ := ⟨odd, .xi D.K_le_E lev, hW, new, fun i => Wq (hQ i) ▸ hℓ⟩
  have χ' (g) : chi (x.comp (down B S C.le (j.comp b))) g = chi x (Subgroup.inclusion C.le g) :=
    Units.ext (congrArg x (push_univ _ _ _ g))
  have γf : chi x γ ^ f = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, xγ, ← map_pow, hζf, map_one]; rfl)
  have ine (i) := C.inert (h𝒞 _ (hQ i)).1
  obtain ⟨jA, _, hj⟩ := push_iwasawa (B := B) (T := S.up C.le) (S := S) C.le subset_rfl (j.comp b)
  obtain ⟨κ', hκ', first⟩ := tie (S.up C.le) (C.goodModulus hS) A R jA (x.comp (down B S C.le (j.comp b)))
    (fun a => (congrArg x (hj a)).trans (xA _)) (gen.up C _) (r.res C.le)
    (Eq.trans (congrArg ρ'.map (RingHom.ext fun a => (congrArg x (push_algebraMap _ _ _ a)).trans (xa _))) hρ)
    (Det.irreducible_iff.2 <| ker_residue (R := R) ▸ Det.irreducibleAt_of_span (Det.map_of _ _)
      (spans _ fun g => Submodule.subset_span ⟨g, trivial, rfl⟩)) ℓ
    (by have := line_pow hpR hℓ m
        rwa [← hm, ← map_pow, MatRep.twist_apply, map_pow (chi x), γf, Units.val_one, one_smul] at this)
    n (fun i => up f (Q i)) ⟨fun i => (ine i).1, fun i h => new.not_mem i (.inl h), fun i k g hg => new.inj i k g (C.le hg)⟩
    (fun i => ⟨(ine i).2.1, (ine i).2.2.1, by
      rw [χ', ← γf, ← χq (hQ i), ← map_pow]
      exact congrArg _ (Subtype.ext ((coe_φ (ine i).1).trans (congrArg (· ^ f) (coe_φ (new.deep i)).symm)))⟩)
    ((χ' _).trans ((map_pow _ γ f).trans γf))
  rw [show (r.res (L := D'.K.toSubgroup) C.le).twist (chi (x.comp (down B S C.le (j.comp b)))) = (r.twist (chi x)).res C.le from
    MonoidHom.ext fun g => by rw [MatRep.twist_apply, χ']; rfl] at hκ'
  obtain ⟨π₀, π1, πk⟩ := C.char
  obtain ⟨κ, hκ, eκ⟩ := hκ'.cores C.le π₀ πk S.level C.primeSet C.unr hW hW' (kerK gN) hc hu new
    (fun i => (same π₀ (fun g hg => (πk g).2 (kerK hg)) (hQ i)).trans π1) (Bundle.ℓ_φ hL)
  have hκ := hκ.smul (x θ)
  rw [mul_comm] at hκ
  obtain ⟨κ, hκ, -⟩ := hκ.cancel hL rig hc hu (mul_mem (by simpa [hm] using pow_mem (regΛ hp) m) (reg fin.1)) fun i => by
    rw [map_smul, Pi.smul_apply, sf_inr_eq_dotProduct, eκ]
    have e (P : Λ[X]) : x (at' B S γ (P.comp (Polynomial.C (η.comp π (inK D.K (Q i).φ) : Λ) * X))) = algebraMap Λ R (P.eval (η (π γ) * ζ)) := by
      rw [xP, xγ, MonoidHom.comp_apply, same π (fun g hg => hπ g (kerK hg)) (hQ i), aeval_algebraMap_apply_eq_algebraMap_eval]; simp
    exact first_dvd C (j.comp b) (t.normRel j η) hΘ' hS gen (fun T h hT => ⟨_, t.dvd j η hT, by rw [lower_down_eul C.primeSet]; exact reg fin.2⟩)
      (reg (WithTop.add_ne_top.1 hfin).1) ((congrArg x hθ).trans (map_mul _ _ _))
      (fun T h hT => ⟨_, hE T hT, by rw [lower, push_at, map_id]⟩) hγ (h𝒞 _ (hQ i)).1 (congrArg Units.val γf)
      (by rw [e, (h𝒞 _ (hQ i)).2.1, map_zero]) (e _ ▸ (h𝒞 _ (hQ i)).2.2) (first i)
  have Wz {g : D.GK} (hg : (g : 𝔾 p) ∈ z.I) : r.twist (chi x) g = r g := by simp [chi_unr x (SZ hz) hg]
  obtain ⟨τ, τI, rτ⟩ := hτ
  have e0 : (r.twist (chi x) φ).charpolyRev.eval 1 = (r φ).charpolyRev.eval (chi x φ : R) := by simp [Amitsur.charpolyRev_smul]
  have := hκ.mem_span hL rig hc hu (.inr hz) (C.tame z hz).1 (C.tame z hz).2 τI hφ (regΛ hX) (by rw [Wz τI, rτ, map_add, map_one])
    (fun g hg => (hI g hg).imp fun n e => by rw [Wz hg, e, map_pow, map_add, map_one]) (fun k y h => ?_) fun h => ?_
  · rwa [e0] at this
  · let P : Λ[X] := ((ρ'.poly ⟨φ ^ f, C.pow_mem φ.2⟩).map (j.comp b)).comp (((k : Λ[X]) * X) ^ f)
    have e : ((ρ'.poly ⟨φ ^ f, C.pow_mem φ.2⟩).map (j.comp b)).map (algebraMap Λ R) = (r (φ ^ f)).charpolyRev := by
      rw [Polynomial.map_map]; exact congrArg (·.poly ⟨φ ^ f, C.pow_mem φ.2⟩) hρ
    refine regI (d.ord_poly_ne_top (P := P) fun h => ?_) X₀ (h.trans (mul_dvd_mul_right ?_ _))
    · have : P.eval 0 = 1 := by simp [P, NeZero.ne f, fun g => (coeff_zero_eq_eval_zero _).symm.trans (ρ'.coeff_zero g)]
      simpa [this] using congrArg (eval 0) h
    · rw [xP, aeval_comp, ← eval_map_algebraMap, e, Amitsur.eval_charpolyRev, map_pow, map_pow, ← _root_.smul_pow, map_mul, aeval_X,
        map_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
      exact _root_.map_dvd Matrix.detMonoidHom (one_sub_dvd_one_sub_pow _ f)
  · have := hsep.eval₂_derivative_ne_zero (.id _) (x := residue R (chi x φ)) (by
      rwa [eval₂_id, eval_map_apply, residue_eq_zero_iff, ← e0])
    rw [eval₂_id, derivative_map, eval_map_apply, residue_ne_zero_iff_isUnit] at this
    simpa [Amitsur.charpolyRev_smul, derivative_comp] using this

end ArtinSoluble.L.Fix
