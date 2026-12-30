import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.KummerCocycles
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.QuadraticEndomorphism
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H (zp)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
lemma root_j (j : Qb →+* Ql l) {z : Ql l} (h : z ^ l = 1) : ∃ u, j u = z := by
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨i, -, e⟩ := (hw.map_of_injective j.injective).eq_pow_of_pow_eq_one h
  exact ⟨w ^ i, by rw [map_pow, e]⟩
lemma norm_eq_prod_cosetRep {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l} (h : T.Emb x j e) (h' : T.Emb y j e')
    (hl : x.IsLocalExtension y) {D' : Subgroup x.D} [Fintype (x.D ⧸ D')] (hD : ∀ g : x.D, g ∈ D' ↔ (g : G) ∈ y.D) {γ : G → PadicHodge.Γ l}
    (hγ : ∀ g ∈ x.D, PadicHodge.res j (γ g) = g) (b : y.K) : e (x.nm y b) = ∏ t : x.D ⧸ D', γ (ot t) (e' b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have ec := emb_comp h h' hl.1 hf
  let _ := f.toAlgebra
  have := hf.fin
  let _ : Algebra x.K (Ql l) := e.toAlgebra
  have : CharZero x.K := e.charZero
  have mH : ∀ g ∈ x.D, γ g ∈ PadicHodge.localGaloisComap j x.k x.P := fun g hg => by
    rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ g hg]; exact hg
  let s : x.D ⧸ D' → (y.K →ₐ[x.K] Ql l) := fun t => ⟨(γ (ot t) : Ql l →+* Ql l).comp e', fun a =>
    (congrArg (γ (ot t)) (ec a)).trans ((mem_decompositionSubgroup_iff_fixes h).1 (mH _ (cosetRep_mem t)) a)⟩
  rw [localNorm_eq₂ hl.1 hf]
  refine (Algebra.norm_eq_prod_embeddings x.K (Ql l) b).trans (Fintype.prod_bijective s ⟨fun t t' H => ?_, fun σ => ?_⟩ _ _
    fun _ => rfl).symm
  · have : (γ (ot t))⁻¹ * γ (ot t') ∈ PadicHodge.localGaloisComap j y.k y.P := (mem_decompositionSubgroup_iff_fixes h').2 fun a => by
      have : γ (ot t) (e' a) = γ (ot t') (e' a) := DFunLike.congr_fun H a
      rw [AlgEquiv.mul_apply, ← this]; exact (γ (ot t)).symm_apply_apply _
    rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, map_mul, map_inv, hγ _ (cosetRep_mem _), hγ _ (cosetRep_mem _)] at this
    rw [← t.out_eq', ← t'.out_eq']
    exact QuotientGroup.eq.2 ((hD _).2 this)
  · obtain ⟨d, hd⟩ := ext_emb h' σ.toRingHom fun b r hb => by
      obtain ⟨a, ha⟩ := rng h.2.1 r
      obtain rfl : f a = b := e'.injective (by rw [ec, ha, hb])
      exact (σ.commutes a).trans (ec a).symm
    have m : d ∈ PadicHodge.localGaloisComap j x.k x.P := (mem_decompositionSubgroup_iff_fixes h).2 fun a => by rw [← ec, ← hd]; exact (σ.commutes a).trans (ec a).symm
    obtain ⟨k, e1⟩ := QuotientGroup.mk_out_eq_mul D' ⟨PadicHodge.res j d, m⟩
    refine ⟨((⟨PadicHodge.res j d, m⟩ : x.D) : x.D ⧸ D'), AlgHom.ext fun b => ?_⟩
    have k1 : γ (k : x.D) ∈ PadicHodge.localGaloisComap j y.k y.P := by
      rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ _ (k : x.D).2]; exact (hD _).1 k.2
    have : γ (ot ((⟨PadicHodge.res j d, m⟩ : x.D) : x.D ⧸ D')) = d * γ (k : x.D) := ((PadicHodge.trans l).inj j).1 (by
      rw [hγ _ (cosetRep_mem _), map_mul, hγ _ (k : x.D).2, ot, e1]; rfl)
    refine Eq.trans ?_ (hd b).symm
    change γ (ot _) (e' b) = _
    rw [this, AlgEquiv.mul_apply, (mem_decompositionSubgroup_iff_fixes h').1 k1]
theorem norm_ex {F : Fld} {P : Ideal Zb} (t : At l F P) {X : Qb} (X0 : X ≠ 0)
    (hX : ∀ g ∈ AutomorphyLiftingStatement.loc F P, g (X ^ l) = X ^ l) :
    ∃ w : AutomorphyLiftingStatement.loc F P, ∀ (D' : Subgroup (AutomorphyLiftingStatement.loc F P)) [Fintype (AutomorphyLiftingStatement.loc F P ⧸ D')],
      (EventuallyNearOne (AutomorphyLiftingStatement.loc F P) fun g => ∀ h : g ∈ AutomorphyLiftingStatement.loc F P, ⟨g, h⟩ ∈ D') → w ∈ D' →
      ∃ y₁ ω : Qb, y₁ ≠ 0 ∧ (∀ h : AutomorphyLiftingStatement.loc F P, h ∈ D' → (h : G) (y₁ ^ l) = y₁ ^ l) ∧ ω ^ l = 1 ∧
        ∀ g ∈ AutomorphyLiftingStatement.loc F P, g (∏ t : _ ⧸ D', ot t y₁) * (ω * X) = g (ω * X) * ∏ t : _ ⧸ D', ot t y₁ := by
  have lp := hl.out.pos
  have fF := t.1
  let x := ptP F t.1 P t.2.1
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P t.2.1 t.2.2
  obtain ⟨e, h⟩ := exists_emb (y := x) hj
  have : ∀ g ∈ Dec P, ∃ γ, PadicHodge.res j γ = g := fun g hg => by rw [← (PadicHodge.trans l).range P j hj] at hg; exact hg
  choose! γ hγ using this
  have γm : ∀ g ∈ Dec P, ∀ g' ∈ Dec P, γ (g * g') = γ g * γ g' := fun g a g' a' =>
    ((PadicHodge.trans l).inj j).1 (by rw [map_mul, hγ _ a, hγ _ a', hγ _ (mul_mem a a')])
  have γj : ∀ g ∈ Dec P, ∀ u, j (g u) = γ g (j u) := fun g a u => by rw [← PadicHodge.res_spec, hγ g a]
  obtain ⟨a, ha⟩ : j (X ^ l) ∈ e.fieldRange := mem_of_fix h.2.1 e.fieldRange (fun a => ⟨a, rfl⟩) fun δ H => by
    rw [← PadicHodge.res_spec, hX _ ((mem_decompositionSubgroup_iff_fixes h).2 fun a => H _ ⟨a, rfl⟩)]
  have a0 : a ≠ 0 := by rintro rfl; exact pow_ne_zero l X0 (j.injective (by rw [← ha]; simp))
  obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x (Units.mk0 a a0)
  refine ⟨⟨w, (weil.le x).2 w.2⟩, fun D' _ op wD => ?_⟩
  have oU : IsOpen (((D'.map (AutomorphyLiftingStatement.loc F P).subtype).comap (PadicHodge.res j) : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [(((PadicHodge.trans l).inj j).2.1.tendsto' 1 1 (map_one _)).eventually op, (opH h).mem_nhds (one_mem _)]
      with δ a b using ⟨⟨_, b⟩, a b b, rfl⟩
  obtain ⟨k, le, fk, ek⟩ := PadicHodge.exact_fld hj F _ oU
  let y := ptP k fk P t.2.1
  have xy : x.IsLocalExtension y := ⟨le, rfl⟩
  obtain ⟨e', h'⟩ := exists_emb (y := y) hj
  have hD : ∀ g : AutomorphyLiftingStatement.loc F P, g ∈ D' ↔ (g : G) ∈ AutomorphyLiftingStatement.loc k P := fun g => by
    have := SetLike.ext_iff.1 ek (γ g)
    simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, Subgroup.mem_inf, hγ _ g.2.1] at this
    refine ⟨fun m => this.2 ⟨g.2, g, m, rfl⟩, fun m => ?_⟩
    obtain ⟨g', m', e⟩ := (this.1 m).2
    rwa [← show g' = g from Subtype.ext e]
  have wy : (w : G) ∈ y.W := by rw [(weil.sub x y xy).1]; exact ⟨w.2, ((hD _).1 wD).2⟩
  have N := @norm_eq_prod_cosetRep l _ x y j e e' h h' xy D' ‹_› hD γ (fun g hg => hγ g hg.1) (weilReciprocityMap y ⟨w, wy⟩)
  rw [← rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y xy w ⟨w, wy⟩ rfl, hw] at N
  have b0 : e' (weilReciprocityMap y ⟨w, wy⟩) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  have mH : ∀ g ∈ AutomorphyLiftingStatement.loc k P, γ g ∈ PadicHodge.localGaloisComap j k P := fun g hg => by
    rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ g hg.1]; exact hg
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (e' (weilReciprocityMap y ⟨w, wy⟩)) lp
  have β0 : β ≠ 0 := by rintro rfl; exact b0 (by rw [← hβ, zero_pow lp.ne'])
  have r1 : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (γ g β / β) ^ l = 1 := fun g hg => by
    rw [div_pow, ← map_pow, hβ, (mem_decompositionSubgroup_iff_fixes h').1 (mH g hg), div_self b0]
  choose! c hc using fun g hg => root_j j (r1 g hg)
  have g0 : ∀ δ : PadicHodge.Γ l, δ β ≠ 0 := fun δ => (map_ne_zero _).2 β0
  obtain ⟨z, yz, hz⟩ := exists_y h' β
  obtain ⟨y₁, y0, hy⟩ := TotallyRealModularity.P.H.h90 (H := AutomorphyLiftingStatement.loc k P) (c := c) z.fd
    (fun g hg n => div_ne_zero (g0 _) β0 (by rw [← hc g hg, n, map_zero])) (fun g hg g' hg' => j.injective (by
      have := g0 (γ g)
      rw [map_mul, γj g hg.1, hc g hg, hc g' hg', hc _ (mul_mem hg hg'), γm g hg.1 g' hg'.1, AlgEquiv.mul_apply, map_div₀]
      field_simp)) fun g hg => j.injective (by
      rw [hc g hg.1, ((hz _).1 (by rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ g hg.1.1]; exact ⟨yz.2 ▸ hg.1.1, hg.2⟩)).2,
        div_self β0, map_one])
  have fq : ∀ g ∈ AutomorphyLiftingStatement.loc k P, γ g (j y₁ / β) = j y₁ / β := fun g hg => by
    have := g0 (γ g)
    rw [map_div₀, ← γj g hg.1, hy g hg, map_mul, hc g hg]; field_simp
  have jX : j X ≠ 0 := (map_ne_zero _).2 X0
  have r2 : ((∏ t : _ ⧸ D', γ (ot t) β) / j X) ^ l = 1 := by
    rw [div_pow, ← Finset.prod_pow, ← map_pow, ← ha]
    simp only [← map_pow, hβ]
    exact (div_eq_one_iff_eq ((map_ne_zero _).2 a0)).2 N.symm
  obtain ⟨ω, hω⟩ := root_j j r2
  have ω1 : ω ^ l = 1 := j.injective (by rw [map_pow, hω, r2, map_one])
  refine ⟨y₁, ω, y0, fun g m => j.injective ?_, ω1, fun g hg => j.injective ?_⟩
  · have m' := (hD _).1 m
    rw [map_pow (g : G), hy _ m', mul_pow, map_mul, map_pow, hc _ m', r1 _ m', one_mul]
  · have jY : j (∏ t : _ ⧸ D', ot t y₁) = (∏ t : _ ⧸ D', γ (ot t) (j y₁ / β)) * j (ω * X) := by
      rw [map_mul, hω, div_mul_cancel₀ _ jX, ← Finset.prod_mul_distrib, map_prod]
      exact Finset.prod_congr rfl fun t _ => by rw [γj _ (cosetRep_mem t).1, ← map_mul, div_mul_cancel₀ _ β0]
    have fQ : γ g (∏ t : _ ⧸ D', γ (ot t) (j y₁ / β)) = ∏ t : _ ⧸ D', γ (ot t) (j y₁ / β) := by
      rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm (⟨g, hg⟩ : AutomorphyLiftingStatement.loc F P)) fun t : _ ⧸ D' => γ (ot t) (j y₁ / β)]
      refine Finset.prod_congr rfl fun t _ => ?_
      obtain ⟨u, m, e⟩ := cosetRep_smul ⟨g, hg⟩ t
      rw [MulAction.toPerm_apply, e, γm _ (mul_mem hg.1 (cosetRep_mem t).1) _ u.2.1, γm _ hg.1 _ (cosetRep_mem t).1, AlgEquiv.mul_apply,
        fq _ ((hD _).1 m), AlgEquiv.mul_apply]
    rw [map_mul, map_mul j (g _), γj g hg.1, γj g hg.1, jY, map_mul (γ g), fQ]; ring
lemma toO {D : Subgroup G} {r : G → (Ql l)ˣ} (h : IsOpenKernelHom D r) {N : ℕ} (N0 : N ≠ 0) (o : ∀ g ∈ D, r g ^ N = 1) :
    ∃ s : G → (Ol l)ˣ, IsOpenKernelHom D s ∧ ∀ g ∈ D, ((s g : Ol l) : Ql l) = r g := by
  have : ∀ g ∈ D, ∃ v : (Ol l)ˣ, ((v : Ol l) : Ql l) = r g := fun g hg => by
    have e : (r g : Ql l) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, o g hg]; rfl
    have m : (r g : Ql l) ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 (TotallyRealModularity.FontaineLaffaille.h.norm_eq_one_of_pow_eq_one_padic N0 e).le
    exact ⟨(IsUnit.of_pow_eq_one (a := (⟨_, m⟩ : Ol l)) (Subtype.ext e) N0).unit, rfl⟩
  choose! s hs using this
  obtain ⟨N, fN, hN⟩ := h.2
  refine ⟨s, ⟨fun a ha b hb => Units.ext (Subtype.ext ?_), N, fN, fun g hg => Units.ext (Subtype.ext ?_)⟩, hs⟩
  · push_cast; rw [hs _ (mul_mem ha hb), hs a ha, hs b hb, h.1 a ha b hb, Units.val_mul]
  · rw [hs g hg.1, hN g hg]; rfl
lemma fz_of {A : Type} [Monoid A] {D : Subgroup G} {r : G → A} (h : IsHom D r) (n : EventuallyNearOne D fun g => r g = 1) : IsOpenKernelHom D r :=
  ⟨h, nr_iff.1 n⟩
lemma fz_mul {A : Type} [CommMonoid A] {D : Subgroup G} {r s : G → A} (h : IsOpenKernelHom D r) (h' : IsOpenKernelHom D s) : IsOpenKernelHom D fun g => r g * s g :=
  fz_of (fun a ha b hb => by simp only [h.1 a ha b hb, h'.1 a ha b hb, mul_mul_mul_comm])
    (((nr_iff.2 h.2).and (nr_iff.2 h'.2)).mono fun g _ e => by simp only [e.1, e.2, mul_one])
theorem lam_Q {F : Fld} {P : Ideal Zb} (t : At l F P) {w : G} (hw : w ∈ AutomorphyLiftingStatement.loc F P) : ∃ (r : G → (Ql l)ˣ) (n : ℕ),
    IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) r ∧ (∀ g ∈ AutomorphyLiftingStatement.loc F P, r g ^ l ^ n = 1) ∧ r w = 1 ∧ ∃ g ∈ AutomorphyLiftingStatement.loc F P, r g ≠ 1 := by
  obtain ⟨ζ, m⟩ := mu_ex (l := l)
  obtain ⟨i, hi, ne⟩ := AbelianSurfaceModularity.TraceFreeEndomorphismSquare.ex_g (l := l) t.1 t.2.1 t.2.2
  have l1 := hl.out.one_lt
  obtain ⟨n, hn⟩ : ∃ n, toZModPow n (ez l i ^ (l - 1) : ℤ_[l]) ≠ toZModPow n 1 := by
    by_contra H
    push Not at H
    have e := ext_of_toZModPow.1 H
    have := ne (l - 1 : ℕ) (by
      rw [zpow_natCast]
      simpa [eps, ez] using congrArg (fun x : ℤ_[l] => algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])) e)
    omega
  obtain _ | n := n
  · exact (hn (Subsingleton.elim (α := ZMod 1) _ _)).elim
  have : Fact (1 < l ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero l1⟩
  let em : G → (ZMod (l ^ (n + 1)))ˣ := fun g => Units.map (toZModPow (n + 1)).toMonoidHom (ez l g)
  have : NeZero ((Monoid.exponent (ZMod (l ^ (n + 1)))ˣ : ℕ) : Ql l) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨θ, hθ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod (l ^ (n + 1)))ˣ (Ql l)
    (a := em i ^ (l - 1)) fun e => hn (by simpa [em] using congrArg Units.val e)
  have fη : IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) fun g => θ (em g ^ (l - 1)) := fz_of
    (fun a _ b _ => by simp only [em, padicCyclotomic_mul, map_mul, mul_pow]) ((nr_fix _ (zn ζ (n + 1) 1)).mono fun g _ e => by
      rw [galois_zn_eq_zn_ez_mul m] at e
      rw [show em g = 1 from Units.ext (by simpa [em] using toZModPow_eq_of_zn_eq m e), one_pow, map_one])
  have oη : ∀ g, θ (em g ^ (l - 1)) ^ l ^ (n + 1) = 1 := fun g => by
    have := pow_card_eq_one (x := em g)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hl.out] at this
    rw [← map_pow, ← pow_mul, show (l - 1) * l ^ (n + 1) = l ^ n * (l - 1) * l by ring, pow_mul, this, one_pow, map_one]
  have := t.1
  have := t.2.1
  have hφ : IsFrob F P (Phi F P)⁻¹ := frob_Phi F P
  obtain ⟨ξ, x1, ⟨N, fN, x2⟩, x3, x4⟩ := (LocalLiftingRing.unr F P _ t.1 t.2.1 hφ).2 (l ^ (n + 1)) (by positivity)
  have fξ : ∀ z : (Ql l)ˣ, z ^ l ^ (n + 1) = 1 → IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) (fun g => z ^ (ξ g).toAdd.val) ∧
      ∀ g, (z ^ (ξ g).toAdd.val) ^ l ^ (n + 1) = 1 := fun z hz =>
    ⟨⟨fun a ha b hb => by
      simp only [x1 a ha b hb, toAdd_mul, ZMod.val_add]; rw [← pow_eq_pow_mod _ hz, pow_add],
      N, fN, fun g hg => by simp [x2 g hg.1 hg.2]⟩, fun g => by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]⟩
  by_cases d : l ∣ (ξ w).toAdd.val
  · obtain ⟨z, hz⟩ := TotallyRealModularity.FontaineLaffaille.h.prim (p := l) hl.out.ne_zero
    have hz' := hz.isUnit_unit hl.out.ne_zero
    have o := fξ (hz.isUnit hl.out.ne_zero).unit (by rw [pow_succ', pow_mul, hz'.pow_eq_one, one_pow])
    refine ⟨_, n + 1, o.1, fun g _ => o.2 g, (hz'.pow_eq_one_iff_dvd _).2 d, _, WeilDeligneTheory.frob_loc hφ, ?_⟩
    simp only [x3, toAdd_ofAdd, ZMod.val_one, pow_one]
    exact hz'.ne_one l1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (((Nat.Prime.coprime_iff_not_dvd hl.out).2 d).symm.pow_right (n + 1)) (Fact.out)
    have i0 : (θ (em w ^ (l - 1)))⁻¹ ^ l ^ (n + 1) = 1 := by rw [inv_pow, oη, inv_one]
    have o := fξ ((θ (em w ^ (l - 1)))⁻¹ ^ k) (by rw [← pow_mul, mul_comm, pow_mul, i0, one_pow])
    refine ⟨_, n + 1, fz_mul fη o.1, fun g _ => by rw [mul_pow, oη, o.2, one_mul], ?_, i,
      ⟨Ideal.inertia_le_stabilizer P hi.1, hi.2⟩, by simpa [x4 i hi] using hθ⟩
    rw [← pow_mul, mul_comm k, pow_eq_pow_mod _ i0, hk, pow_one, mul_inv_cancel]
theorem lam_ex {F : Fld} {P : Ideal Zb} (t : At l F P) {w : G} (hw : w ∈ AutomorphyLiftingStatement.loc F P) : ∃ (r : G → (Ol l)ˣ) (n : ℕ),
    IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) r ∧ (∀ g ∈ AutomorphyLiftingStatement.loc F P, r g ^ l ^ n = 1) ∧ r w = 1 ∧ ∃ g ∈ AutomorphyLiftingStatement.loc F P, r g ≠ 1 := by
  obtain ⟨r, n, a, b, c, g, d, e⟩ := lam_Q t hw
  obtain ⟨s, a', hs⟩ := toO a (pow_ne_zero _ hl.out.ne_zero) b
  refine ⟨s, n, a', fun g hg => Units.ext (Subtype.ext ?_), Units.ext (Subtype.ext ?_), g, d, fun h => e (Units.ext ?_)⟩
  · push_cast; rw [hs g hg, ← Units.val_pow_eq_pow_val, b g hg]; rfl
  · rw [hs w hw, c]; rfl
  · rw [← hs g d, h]; rfl
end TotallyRealModularity.H.r
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
instance chr : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (residue (Ol l))]; exact LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1))
def zk (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom dvd_rfl _
lemma natCast_val_eq_zmodEmbedding (a : ZMod l) : (a.val : kl l) = zk l a := by rw [zk, ZMod.castHom_apply, ZMod.cast_eq_val]
lemma residue_cyclotomic_eq_zmodEmbedding (g : G) : residue _ (eo l g) = zk l (eb l g) := (residue_padicInt _).trans (natCast_val_eq_zmodEmbedding _)
lemma rootOfUnityPow_injective (m : IsCompatibleRootsOfUnity₂ l ζ) {a b : ZMod l} (h : zp (ζ 1) a = zp (ζ 1) b) : a = b :=
  ZMod.val_injective _ ((m 1).1.pow_inj (by simpa using ZMod.val_lt a) (by simpa using ZMod.val_lt b) h)
lemma teichmuller_eq_of_residue_eq {u v : (Ol l)ˣ} (a : Tm ((u : Ol l) : Ql l)) (b : Tm ((v : Ol l) : Ql l))
    (e : residue _ (u : Ol l) = residue _ (v : Ol l)) : u = v :=
  Units.ext (Subtype.ext (TotallyRealModularity.FontaineLaffaille.h.sep a b (by
    simpa using LocalLiftingRing.res_eq_zero.1 (show residue _ ((u : Ol l) - v) = 0 by rw [map_sub, e, sub_self]))))
lemma teichmuller_mul₃ {x y : Ql l} (a : Tm x) (b : Tm y) : Tm (x * y) := by
  obtain ⟨n, a, a'⟩ := a
  obtain ⟨m, b, b'⟩ := b
  exact ⟨n * m, Nat.Coprime.mul_left a b, by rw [mul_pow, pow_mul, a', mul_comm n, pow_mul, b']; simp⟩
lemma teichmuller_one : Tm (((1 : (Ol l)ˣ) : Ol l) : Ql l) := ⟨1, by simp, by simp⟩
variable {D : Subgroup G}
lemma teich {α : G → kl l} (h0 : ∀ g ∈ D, α g ≠ 0) (h : IsOpenKernelHom D α) :
    ∃ μ : G → (Ol l)ˣ, IsOpenKernelHom D μ ∧ ∀ g ∈ D, Tm ((μ g : Ol l) : Ql l) ∧ residue _ (μ g : Ol l) = α g := by
  have : ∀ g ∈ D, ∃ u : (Ol l)ˣ, Tm ((u : Ol l) : Ql l) ∧ residue _ (u : Ol l) = α g := fun g hg => by
    obtain ⟨x, e⟩ := residue_surjective (α g)
    obtain ⟨w, a, b⟩ := TotallyRealModularity.FontaineLaffaille.h.teich (x := (x : Ql l)) ((nle x).antisymm (not_lt.1 fun n => h0 g hg (e ▸ LocalLiftingRing.res_eq_zero.2 n)))
    have e' : residue _ x = residue _ (⟨w, mem_padicClosureIntegers_iff_norm_le_one₂.2 a.n.le⟩ : Ol l) := by
      rw [← sub_eq_zero, ← map_sub]; exact LocalLiftingRing.res_eq_zero.2 b
    exact ⟨((residue_ne_zero_iff_isUnit (⟨w, mem_padicClosureIntegers_iff_norm_le_one₂.2 a.n.le⟩ : Ol l)).1 (e' ▸ e ▸ h0 g hg)).unit, a, e'.symm.trans e⟩
  choose! μ a b using this
  refine ⟨μ, fz_of (fun x hx y hy => teichmuller_eq_of_residue_eq (a _ (mul_mem hx hy)) (by push_cast; exact teichmuller_mul₃ (a x hx) (a y hy)) ?_)
    ((fz_nr h).mono fun g hg e => teichmuller_eq_of_residue_eq (a g hg) teichmuller_one (by rw [b g hg, e]; simp)), fun g hg => ⟨a g hg, b g hg⟩⟩
  rw [Units.val_mul, map_mul, b _ (mul_mem hx hy), b x hx, b y hy, h.1 x hx y hy]
def hm {ψ : G → (Ol l)ˣ} (h : IsOpenKernelHom D ψ) : D →* (Ol l)ˣ := MonoidHom.mk' (fun g => ψ g) fun a b => h.1 _ a.2 _ b.2
lemma nebentypusUnramifiedTwist_ker {ψ : G → (Ol l)ˣ} (h : IsOpenKernelHom D ψ) : EventuallyNearOne D fun g => ∀ m : g ∈ D, ⟨g, m⟩ ∈ (hm h).ker := (fz_nr h).mono fun _ _ e _ => e
lemma fin_q {D' : Subgroup D} (op : EventuallyNearOne D fun g => ∀ h : g ∈ D, ⟨g, h⟩ ∈ D') : Finite (D ⧸ D') := by
  obtain ⟨N, fN, h⟩ := nr_iff.1 op
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  have : D'.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf D) fun g m => h g ⟨g.2, m⟩ g.2
  exact Subgroup.finite_quotient_of_finiteIndex
lemma kummer (m : IsCompatibleRootsOfUnity₂ l ζ) {H : Subgroup G} {f : G → kl l} (hf : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + zk l (eb l g) * f h)
    (n : EventuallyNearOne H fun g => f g = 0) (r : ∀ g ∈ H, f g ∈ (⊥ : Subfield (kl l))) :
    ∃ (f₀ : G → ZMod l) (X : Qb), X ≠ 0 ∧ ∀ g ∈ H, zk l (f₀ g) = f g ∧ g X = zp (ζ 1) (f₀ g) * X := by
  have z : ζ 1 ^ l = 1 := by simpa using (m 1).1.pow_eq_one
  have : ∀ g ∈ H, ∃ a, zk l a = f g := fun g hg => by
    have := r g hg
    rwa [← ZMod.fieldRange_castHom_eq_bot l] at this
  choose! f₀ e using this
  obtain ⟨N, fN, hN⟩ := nr_iff.1 n
  obtain ⟨X, X0, hX⟩ := h90 (H := H) (c := fun g => zp (ζ 1) (f₀ g)) fN (fun _ _ => zmodPow_ne_zero z _) (fun g hg h hh => by
    rw [galois_zmodPow_eq_modCyclotomic_mul g z, ← zmodPow_add z]; congr 1
    exact (zk l).injective (by rw [map_add, map_mul, e _ (mul_mem hg hh), e g hg, e h hh, hf g hg h hh])) fun g hg => by
      rw [show f₀ g = 0 from (zk l).injective (by rw [e g hg.1, hN g hg, map_zero]), zmodPow_zero]
  exact ⟨f₀, X, X0, fun g hg => ⟨e g hg, hX g hg⟩⟩
variable {F : Fld} {P : Ideal Zb} {ψ : G → (Ol l)ˣ} {f : G → kl l}
theorem caseA (hP : P.IsMaximal) (le : D ≤ Dec P) (m : IsCompatibleRootsOfUnity₂ l ζ) (hψ : IsOpenKernelHom D ψ) (tm : ∀ g ∈ D, Tm ((ψ g : Ol l) : Ql l))
    (hf : ∀ g ∈ D, ∀ h ∈ D, f (g * h) = f g + residue _ (eo l g * ψ g) * f h) (n : EventuallyNearOne D fun g => f g = 0)
    (r : ∀ g ∈ D, f g ∈ (⊥ : Subfield (kl l))) (n1 : ∃ g ∈ D, ψ g ≠ 1) :
    ∃ c e, Good ζ D P ψ c ∧ ∀ g ∈ D, residue _ (c g) = f g + (residue _ (eo l g * ψ g) - 1) * e := by
  have z : ζ 1 ^ l = 1 := by simpa using (m 1).1.pow_eq_one
  have := fin_q (nebentypusUnramifiedTwist_ker hψ)
  have := Fintype.ofFinite (D ⧸ (hm hψ).ker)
  obtain ⟨f₀, X, X0, hX⟩ := kummer m (H := (hm hψ).ker.map D.subtype) (f := f) (by
    rintro _ ⟨g, a, rfl⟩ _ ⟨h, b, rfl⟩
    have : ψ g = 1 := a
    simpa [this, residue_cyclotomic_eq_zmodEmbedding] using hf _ g.2 _ h.2) (Eventually.mono n fun g a b => a (Subgroup.map_subtype_le _ b))
    fun g b => r g (Subgroup.map_subtype_le _ b)
  obtain ⟨y, s, rfl⟩ := sys_ex (l := l) X0
  have c0 : (Fintype.card (D ⧸ (hm hψ).ker) : kl l) ≠ 0 := fun e => by
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card l ((CharP.cast_eq_zero_iff (kl l) l _).1 e)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have e1 : ψ g ^ l = 1 := by
      have := pow_orderOf_eq_one (g : D ⧸ (hm hψ).ker)
      rw [hq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow] at this
      exact this
    obtain ⟨k, k1, k2⟩ := tm g g.2
    have e2 : ψ g ^ k = 1 := Units.ext (Subtype.ext (by push_cast; exact k2))
    have : (g : D ⧸ (hm hψ).ker) = 1 := (QuotientGroup.eq_one_iff _).2 ((pow_eq_one_iff_of_coprime k1).1 ⟨e2, e1⟩)
    rw [this, orderOf_one] at hq
    exact hl.out.ne_one hq.symm
  obtain ⟨b, hb⟩ := residue_surjective (Fintype.card (D ⧸ (hm hψ).ker) : kl l)⁻¹
  obtain ⟨c, k, gd, hk⟩ := transfer hP le m s (nebentypusUnramifiedTwist_ker hψ) (fun h a => by
    rw [← s.2, map_pow, Nat.zero_add, (hX h ⟨h, a, rfl⟩).2, mul_pow, zmodPow_pow_eq_one z, one_mul]) hψ.1 (fun _ a => a) n1 b
  refine ⟨c, residue _ b * ∑ t : D ⧸ (hm hψ).ker, f (ot t), gd, fun g hg => ?_⟩
  lift g to D using hg
  have key : ∀ t : D ⧸ (hm hψ).ker, residue _ (b * ψ (ot (g • t))) * ((k g t).val : kl l) =
      residue _ b * (f g + residue _ (eo l g * ψ g) * f (ot t) - f (ot (g • t))) := fun t => by
    obtain ⟨h, a, e⟩ := cosetRep_smul g t
    have e' : g * ot t = ot (g • t) * (h⁻¹ : D) := by rw [e]; simp
    obtain ⟨x1, x2⟩ := hX _ ⟨h⁻¹, inv_mem a, rfl⟩
    have := (hk g).1 t
    rw [← AlgEquiv.mul_apply, e', AlgEquiv.mul_apply] at this
    erw [x2] at this
    rw [map_mul, galois_zmodPow_eq_modCyclotomic_mul _ z] at this
    rw [← rootOfUnityPow_injective m (mul_right_cancel₀ ((map_ne_zero _).2 X0) this), ← hf _ g.2 _ (cosetRep_mem t), e', hf _ (cosetRep_mem _) _ (h⁻¹).2,
      natCast_val_eq_zmodEmbedding, map_mul, map_mul, map_mul, x1, residue_cyclotomic_eq_zmodEmbedding, Subgroup.coe_subtype]
    ring
  have := Equiv.sum_comp (MulAction.toPerm g) fun t : D ⧸ (hm hψ).ker => f (ot t)
  simp only [MulAction.toPerm_apply] at this
  rw [(hk g).2, Finset.sum_congr rfl fun t _ => key t, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, this, Finset.sum_const, hb, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring
theorem caseB (l2 : l ≠ 2) (t : At l F P) (m : IsCompatibleRootsOfUnity₂ l ζ)
    (hf : ∀ g ∈ loc F P, ∀ h ∈ loc F P, f (g * h) = f g + zk l (eb l g) * f h) (n : EventuallyNearOne (loc F P) fun g => f g = 0)
    (r : ∀ g ∈ loc F P, f g ∈ (⊥ : Subfield (kl l))) :
    ∃ (s : G → (Ol l)ˣ) (c : G → Ol l) (e : kl l), IsOpenKernelHom (loc F P) s ∧ Good ζ (loc F P) P (fun g => s g * s g) c ∧
      ∀ g ∈ loc F P, residue _ (s g : Ol l) = 1 ∧ residue _ (c g) = f g + (zk l (eb l g) - 1) * e := by
  have z : ζ 1 ^ l = 1 := by simpa using (m 1).1.pow_eq_one
  obtain ⟨f₀, X, X0, hX⟩ := kummer m hf n r
  obtain ⟨w, hw⟩ := norm_ex t X0 fun g hg => by rw [map_pow, (hX g hg).2, mul_pow, zmodPow_pow_eq_one z, one_mul]
  obtain ⟨s, N, fs, s1, s2, g₀, s3, s4⟩ := lam_ex t w.2
  have := fin_q (nebentypusUnramifiedTwist_ker fs)
  have := Fintype.ofFinite (loc F P ⧸ (hm fs).ker)
  obtain ⟨y₁, ω, y0, fy, ω1, hy⟩ := hw (hm fs).ker (nebentypusUnramifiedTwist_ker fs) s2
  obtain ⟨y, sy, rfl⟩ := sys_ex (l := l) y0
  have rs : ∀ g ∈ loc F P, residue _ (s g : Ol l) = 1 := fun g hg => iterateFrobenius_inj (kl l) l N (by
    rw [iterateFrobenius_def, ← map_pow, ← Units.val_pow_eq_pow_val, s1 g hg]; simp)
  obtain ⟨c, k, gd, hk⟩ := transfer (D := loc F P) t.2.1 inf_le_left m sy (nebentypusUnramifiedTwist_ker fs) (fun h a => by rw [← sy.2]; exact fy h a)
    (fz_mul fs fs).1 (fun h a => by rw [show s h = 1 from a, mul_one]) ⟨g₀, s3, fun e => s4
      ((pow_eq_one_iff_of_coprime (((Nat.coprime_primes Nat.prime_two hl.out).2 l2.symm).pow_right N)).1
        ⟨(pow_two _).trans e, s1 _ s3⟩)⟩ 1
  obtain ⟨i, -, rfl⟩ := (show IsPrimitiveRoot (ζ 1) l by simpa using (m 1).1).eq_pow_of_pow_eq_one ω1
  refine ⟨s, c, i, fs, gd, fun g hg => ⟨rs g hg, ?_⟩⟩
  lift g to loc F P using hg
  have e := hy g g.2
  have p : ∀ (S : Finset (loc F P ⧸ (hm fs).ker)), ∏ t ∈ S, zp (ζ 1) (k g t) = zp (ζ 1) (∑ t ∈ S, k g t) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [zmodPow_zero]
    | insert a S h ih => rw [Finset.prod_insert h, Finset.sum_insert h, zmodPow_add z, ih]
  have q := Equiv.prod_comp (MulAction.toPerm g) fun t : loc F P ⧸ (hm fs).ker => ot t (y 1)
  simp only [MulAction.toPerm_apply] at q
  rw [map_prod, Finset.prod_congr rfl fun t _ => (hk g).1 t, Finset.prod_mul_distrib, p, q, map_mul, ← zmodPow_natCast z,
    galois_zmodPow_eq_modCyclotomic_mul _ z, (hX g g.2).2] at e
  have Y0 : ∏ t : loc F P ⧸ (hm fs).ker, ot t (y 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 y0
  have : ∑ t, k g t + i = eb l g * i + f₀ g := rootOfUnityPow_injective m (mul_right_cancel₀ (mul_ne_zero X0 Y0) (by
    rw [zmodPow_add z, zmodPow_add z]; linear_combination e))
  have := congrArg (zk l) this
  rw [map_add, map_add, map_mul, map_natCast, (hX g g.2).1, map_sum] at this
  simp only [(hk g).2, one_mul, Units.val_mul, map_mul, rs _ (cosetRep_mem _), natCast_val_eq_zmodEmbedding]
  linear_combination this
end TotallyRealModularity.H.r
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
section tri
variable {k : Type} [Field k] {D : Subgroup G}
lemma eig {ρ : Rep 2 k} (h : ¬ Irr D ρ) : ∃ v : Fin 2 → k, v ≠ 0 ∧
    ∀ g ∈ D, v 0 * ((ρ g).val *ᵥ v) 1 = v 1 * ((ρ g).val *ᵥ v) 0 := by
  simp only [Irr, not_forall, not_or] at h
  obtain ⟨V, st, n0, n1⟩ := h
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n0
  refine ⟨v, v0, fun g hg => by_contra fun n => n1 (eq_top_iff.2 fun u _ => ?_)⟩
  have hw := st g hg v hv
  generalize (ρ g).val *ᵥ v = w at *
  have d := mul_inv_cancel₀ (sub_ne_zero.2 n)
  generalize (v 0 * w 1 - v 1 * w 0)⁻¹ = x at d
  convert V.add_mem (V.smul_mem ((u 0 * w 1 - u 1 * w 0) * x) hv) (V.smul_mem ((v 0 * u 1 - v 1 * u 0) * x) hw) using 1
  ext i; fin_cases i <;> simp
  · linear_combination -u 0 * d
  · linear_combination -u 1 * d
def Tri (S : Subfield k) (D : Subgroup G) (ρ : Rep 2 k) : Prop := ∃ (Z : GL (Fin 2) k) (a b d : G → k), ∀ g ∈ D,
  (ρ g).val * Z.val = Z.val * !![a g, b g; 0, d g] ∧ b g / d g ∈ S
lemma tri0 [CharP k l] {ρ : Rep 2 k} (h : ¬ Irr D ρ) (o : ∀ g ∈ D, ∀ i j, (ρ g).val i j ∈ (⊥ : Subfield k)) :
    Tri ⊥ D ρ := by
  obtain ⟨v, v0, hv⟩ := eig h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv
  by_cases v1 : v 1 = 0
  · have : v 0 ≠ 0 := fun e => v0 (by ext i; fin_cases i <;> simpa)
    refine ⟨1, fun g => (ρ g).val 0 0, fun g => (ρ g).val 0 1, fun g => (ρ g).val 1 1, fun g hg =>
      ⟨?_, div_mem (o g hg _ _) (o g hg _ _)⟩⟩
    have : (ρ g).val 1 0 = 0 := by simpa [v1, this] using hv g hg
    ext i j; fin_cases i <;> fin_cases j <;> simp [this]
  obtain ⟨s, hs⟩ : ∃ s, v 0 = s * v 1 := ⟨v 0 / v 1, by field_simp⟩
  have e : ∀ g ∈ D, (ρ g).val 0 0 * s + (ρ g).val 0 1 = s * ((ρ g).val 1 0 * s + (ρ g).val 1 1) := fun g hg =>
    mul_left_cancel₀ (mul_ne_zero v1 v1) (by have := hv g hg; rw [hs] at this; linear_combination -this)
  by_cases m : s ∈ (⊥ : Subfield k)
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, 1; 1, 0] (by simp), fun g => (ρ g).val 1 0 * s + (ρ g).val 1 1,
      fun g => (ρ g).val 1 0, fun g => (ρ g).val 0 0 - s * (ρ g).val 1 0, fun g hg =>
      ⟨?_, div_mem (o g hg _ _) (sub_mem (o g hg _ _) (mul_mem m (o g hg _ _)))⟩⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e g hg]
  · have fr := fun {x : k} => Subfield.mem_bot_iff_pow_eq_self k l (x := x)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, s ^ l; 1, 1] (by
      simpa [sub_eq_zero, eq_comm] using fun e => m (fr.2 e)), fun g => (ρ g).val 1 0 * s + (ρ g).val 1 1,
      fun _ => 0, fun g => (ρ g).val 1 0 * s ^ l + (ρ g).val 1 1, fun g hg => ⟨?_, by simp⟩⟩
    have e' := congrArg (· ^ l) (e g hg)
    simp only [add_pow_char, mul_pow, fun i j => fr.1 (o g hg i j)] at e'
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e g hg, e']
end tri
lemma tri {D : Subgroup G} {ρ : Rep 2 (kl l)} (h : ¬ Irr D ρ) (o : OvP D ρ) : Tri ⊥ D ρ := by
  obtain ⟨Y, o⟩ := o
  have c : ∀ v, Y.val *ᵥ Y⁻¹.val *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  obtain ⟨Z, a, b, d, H⟩ := tri0 (l := l) (D := D) (ρ := fun g => Y⁻¹ * ρ g * Y) (fun i => h fun V st => by
    rcases i (V.comap (Matrix.mulVecLin Y.val)) (fun g hg v hv => by
      change Y.val *ᵥ _ ∈ V
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c]
      exact st g hg _ hv) with e | e
    · refine Or.inl (eq_bot_iff.2 fun v hv => ?_)
      have : Y⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Y.val) := (c v).symm ▸ hv |> fun x : Y.val *ᵥ _ ∈ V => x
      rw [e, Submodule.mem_bot] at this
      rw [← c v, this, Matrix.mulVec_zero]; rfl
    · refine Or.inr (eq_top_iff.2 fun v _ => ?_)
      have : Y⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Y.val) := e ▸ Submodule.mem_top
      exact c v ▸ (this : Y.val *ᵥ _ ∈ V)) o
  refine ⟨Y * Z, a, b, d, fun g hg => ⟨?_, (H g hg).2⟩⟩
  rw [Units.val_mul, mul_assoc Y.val, ← (H g hg).1]
  simp [← mul_assoc]
end TotallyRealModularity.H.r
namespace TotallyRealModularity.H
open r
theorem reducibleLocalLiftImplication_holds : ReducibleLocalLiftImplication := by
  intro K l hl w F P ρb R hP ni ov
  obtain ⟨ζ, m⟩ := mu_ex (l := l)
  have l2 : l ≠ 2 := by have := R.five; omega
  have t : At l F P := ⟨R.fF, R.max, hP⟩
  obtain ⟨Z, a, b, d, H⟩ := tri ni ov
  have T : ∀ g ∈ loc F P, (Z⁻¹ * ρb g * Z).val = !![a g, b g; 0, d g] := fun g hg => by
    rw [Units.val_mul, Units.val_mul, mul_assoc, (H g hg).1, Units.inv_mul_cancel_left]
  have mu : ∀ g ∈ loc F P, ∀ h ∈ loc F P, a (g * h) = a g * a h ∧ b (g * h) = a g * b h + b g * d h ∧
      d (g * h) = d g * d h := fun g hg h hh => by
    have : (Z⁻¹ * ρb (g * h) * Z).val = (Z⁻¹ * ρb g * Z).val * (Z⁻¹ * ρb h * Z).val := by
      rw [← Units.val_mul, R.fz.1 g hg h hh]; congr 1; group
    rw [T g hg, T h hh, T _ (mul_mem hg hh), Matrix.mul_fin_two] at this
    exact ⟨by simpa using congrFun (congrFun this 0) 0, by simpa using congrFun (congrFun this 0) 1,
      by simpa using congrFun (congrFun this 1) 1⟩
  have nr : EventuallyNearOne (loc F P) fun g => a g = 1 ∧ b g = 0 := (fz_nr R.fz).mono fun g hg e => by
    have := T g hg
    rw [e, mul_one, inv_mul_cancel] at this
    exact ⟨by simpa using (congrFun (congrFun this 0) 0).symm, by simpa using (congrFun (congrFun this 0) 1).symm⟩
  let wo : G → (Ol l)ˣ := fun g => Units.map (zO l).toMonoidHom (w g)
  have dt : ∀ g ∈ loc F P, residue _ (eo l g * wo g) * (a g * d g) = 1 := fun g hg => by
    have := congrArg Matrix.det (T g hg)
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj', Matrix.det_fin_two_of, mul_zero, sub_zero] at this
    rw [← this, ← R.det g hg, natCast_val_eq_zmodEmbedding, SerreNebentypus.eZ, map_mul, map_mul, residue_cyclotomic_eq_zmodEmbedding, ← natCast_val_eq_zmodEmbedding (toZMod _), ← residue_padicInt]; rfl
  have ad : ∀ g ∈ loc F P, a g ≠ 0 ∧ d g ≠ 0 := fun g hg => mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (dt g hg))
  obtain ⟨μ, fμ, hμ⟩ := teich (fun g hg => (ad g hg).1) (fz_of (fun g hg h hh => (mu g hg h hh).1) (nr.mono fun _ _ e => e.1))
  have fw : IsOpenKernelHom (loc F P) wo := fz_of (fun g hg h hh => by simp only [wo, R.tch.fz.1 g hg h hh, map_mul])
    ((fz_nr R.tch.fz).mono fun g _ e => by simp only [wo, e, map_one])
  have fψ := fz_mul fw (fz_mul fμ fμ)
  have tw : ∀ g ∈ loc F P, Tm ((wo g : Ol l) : Ql l) := fun g hg => ⟨l - 1,
    (Nat.coprime_self_sub_left hl.out.pos).2 (by simp), by
      have : wo g ^ (l - 1) = 1 := by simp only [wo, ← map_pow, R.tch.ord g hg, map_one]
      simpa using congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) this⟩
  have θ : ∀ g ∈ loc F P, residue _ (eo l g * (wo g * (μ g * μ g) : (Ol l)ˣ)) * d g = a g := fun g hg => by
    have := dt g hg
    simp only [Units.val_mul, map_mul, (hμ g hg).2] at this ⊢
    linear_combination a g * this
  have hf : ∀ g ∈ loc F P, ∀ h ∈ loc F P, b (g * h) / d (g * h) =
      b g / d g + residue _ (eo l g * (wo g * (μ g * μ g) : (Ol l)ˣ)) * (b h / d h) := fun g hg h hh => by
    have := (ad g hg).2
    have := (ad h hh).2
    rw [(mu g hg h hh).2.1, (mu g hg h hh).2.2, ← θ g hg]; field_simp; ring
  have n0 : EventuallyNearOne (loc F P) fun g => b g / d g = 0 := nr.mono fun g _ e => by rw [e.2, zero_div]
  obtain ⟨s, c, e, fs, gd, hc⟩ : ∃ (s : G → (Ol l)ˣ) (c : G → Ol l) (e : kl l), IsOpenKernelHom (loc F P) s ∧
      r.Good ζ (loc F P) P (fun g => wo g * (μ g * μ g) * (s g * s g)) c ∧ ∀ g ∈ loc F P, residue _ (s g : Ol l) = 1 ∧
      residue _ (c g) = b g / d g + (residue _ (eo l g * (wo g * (μ g * μ g) : (Ol l)ˣ)) - 1) * e := by
    by_cases n : ∃ g ∈ loc F P, wo g * (μ g * μ g) ≠ 1
    · obtain ⟨c, e, gd, hc⟩ := caseA (D := loc F P) (f := fun g => b g / d g) R.max inf_le_left m fψ (fun g hg => by
        push_cast; exact teichmuller_mul₃ (tw g hg) (teichmuller_mul₃ (hμ g hg).1 (hμ g hg).1)) hf n0 (fun g hg => (H g hg).2) n
      exact ⟨fun _ => 1, c, e, fz_of (fun _ _ _ _ => (mul_one _).symm) (Eventually.of_forall fun _ _ => rfl),
        by simpa only [mul_one] using gd, fun g hg => ⟨by simp, hc g hg⟩⟩
    · push Not at n
      obtain ⟨s, c, e, fs, gd, hc⟩ := caseB (f := fun g => b g / d g) l2 t m (fun g hg h hh => by
        simpa only [n g hg, Units.val_one, mul_one, residue_cyclotomic_eq_zmodEmbedding] using hf g hg h hh) n0 fun g hg => (H g hg).2
      exact ⟨s, c, e, fs, ⟨fun g hg h hh => by simpa only [n g hg, one_mul] using gd.twistedCocycle₃ g hg h hh, gd.cont, gd.kum⟩,
        fun g hg => by simpa only [n g hg, Units.val_one, mul_one, residue_cyclotomic_eq_zmodEmbedding] using hc g hg⟩
  let U : GL (Fin 2) (kl l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, e; 0, 1] (by simp)
  refine assemble K l2 t m gd (fz_mul fμ fs) (fz_mul fψ (fz_mul fs fs)) (fun g _ => ?_) (Z * U) fun g hg => ?_
  · change (wo g : Ol l) * _ = _
    push_cast; ring
  · rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, mul_assoc Z, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc]
    refine Units.ext ?_
    rw [Units.val_mul, T g hg, Units.val_mul]
    obtain ⟨x, hx⟩ : ∃ x, x = residue _ (((eu l g * (wo g * (μ g * μ g) * (s g * s g)))⁻¹ : (Ol l)ˣ) : Ol l) := ⟨_, rfl⟩
    have i : residue _ (eo l g * (wo g * (μ g * μ g) : (Ol l)ˣ)) * x = 1 := by
      have := congrArg (residue (Ol l)) (eu l g * (wo g * (μ g * μ g) * (s g * s g))).mul_inv
      rw [map_mul, ← hx] at this
      simpa only [Units.val_mul, map_mul, (hc g hg).1, mul_one, map_one, coe_cyclotomicUnit] using this
    have ax : a g * x = d g := by rw [← θ g hg]; linear_combination d g * i
    have v : (red (sg (fun g => μ g * s g) (fun g => wo g * (μ g * μ g) * (s g * s g)) c) g).val =
        !![a g, residue _ (c g) * d g; 0, d g] := by
      have a1 : residue _ ((μ g * s g : (Ol l)ˣ) : Ol l) = a g := by
        rw [Units.val_mul, map_mul, (hμ g hg).2, (hc g hg).1, mul_one]
      rw [← ax]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact a1
      · exact (map_mul (residue _) _ _).trans (by rw [map_mul, a1, ← hx]; simp; ring)
      · exact map_zero (residue (Ol l))
      · exact (map_mul (residue _) _ _).trans (by rw [a1, ← hx]; simp)
    have := (ad g hg).2
    rw [v, (hc g hg).2, add_mul, div_mul_cancel₀ _ this, mul_right_comm, sub_mul, θ g hg]
    change _ * !![1, e; 0, 1] = !![1, e; 0, 1] * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
end TotallyRealModularity.H
end
end
