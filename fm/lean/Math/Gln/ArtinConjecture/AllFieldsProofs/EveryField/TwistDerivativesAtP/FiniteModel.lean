import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralLeibnizRule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.DeterminantVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B] {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ}

theorem c3_root {Q : Polynomial R} {α : E.Λ} (hQ : Q.Monic) (sroot : R.r (Q.eval (algebraMap _ R α - 1)) = 0)
    (ssimple : R.r (Q.derivative.eval (algebraMap _ R α - 1)) ≠ 0) :
    ∃ a : R, Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α := by
  haveI : IsArtinianRing R.S := IsArtinianRing.of_finite E.κ R.S
  have nil : IsNilpotent (maximalIdeal R.S) :=
    (isArtinianRing_iff_isNilpotent_maximalIdeal R.S).mp inferInstance
  haveI : IsAdicComplete (maximalIdeal R.S) R.S := complete_of_nilpotent nil
  have hmem : ∀ z : R.S, z ∈ maximalIdeal R.S ↔ R.r z = 0 := fun z => by
    rw [mem_maximalIdeal, mem_nonunits_iff, Lat.unit_iff_r, not_not]
  obtain ⟨b, hb, hb'⟩ := HenselianRing.is_henselian (I := maximalIdeal R.S) Q hQ (algebraMap _ R α - 1)
    ((hmem _).2 sroot) ((Lat.unit_iff_r.2 ssimple).map (Ideal.Quotient.mk _))
  refine ⟨b + 1, by simpa using hb, ?_⟩
  have h := (hmem _).1 hb'
  rw [map_sub, sub_eq_zero] at h
  rw [map_add, h, map_sub, Lat.r_const, map_one, sub_add_cancel]

theorem c3_twist_spec {Q : Polynomial R} {α : E.Λ} (hQ : Q.Monic) (sroot : R.r (Q.eval (algebraMap _ R α - 1)) = 0)
    (ssimple : R.r (Q.derivative.eval (algebraMap _ R α - 1)) ≠ 0)
    (hex : ∀ {a : R}, R.r a = algebraMap _ _ α → ∃ ψ : τ.T'.LevelClassGroup →* R, IsCont E.Λ ψ ∧
      (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
      ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = a) :
    IsCont E.Λ (τ.twist χ Q α) ∧
    (∀ g, τ.lam (τ.T'.toCl g) = 1 → τ.twist χ Q α (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
    let a := τ.twist χ Q α (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α := by
  obtain ⟨a, ha, hr⟩ := c3_root hQ sroot ssimple
  obtain ⟨ψ, c, hl, hv⟩ := hex hr
  unfold Line.twist
  refine Classical.epsilon_spec (p := fun ψ : τ.T'.LevelClassGroup →* R => IsCont E.Λ ψ ∧
    (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
    let a := ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α) ⟨ψ, c, hl, ?_⟩
  simp only [hv]
  exact ⟨ha, hr⟩

theorem classGroup_map_toCl (l : τ.T ≤ τ.T') (g : D.K.G) : (Cl.map le_rfl l : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) (τ.T'.toCl g) = τ.T.toCl g :=
  congrArg τ.T.toCl (Subtype.ext (by simp))

theorem c3_orbit (w : Place p) : ∃ h : D.K.G, (h : 𝔾 p) • w = Fld.Prime.place (Quotient.mk'' w : D.K.Prime) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk'' w : D.K.Prime))

theorem c3_lam_clKer (g : D.K.G) (hg : g ∈ clKer D.K.G τ.T.set) : τ.lam (τ.T'.toCl g) = 1 := by
  let f (m : ℕ) : D.K.G →* Multiplicative (ZMod (p ^ m)) :=
    (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) m).toAddMonoidHom).comp
      (τ.lam.toMonoidHom.comp τ.T'.toCl.toMonoidHom)
  have fapp : ∀ m x, Multiplicative.toAdd (f m x) = PadicInt.toZModPow m (Multiplicative.toAdd (τ.lam (τ.T'.toCl x))) :=
    fun _ _ => rfl
  have ker1 : ∀ x ∈ clKer D.K.G τ.T'.set, τ.T'.toCl x = 1 := fun x hx => (QuotientGroup.eq_one_iff x).2 hx
  have key : ∀ m, f m g = 1 := by
    intro m
    have hU : clKer D.K.G τ.T.set ≤ (f m).ker := by
      apply sInf_le
      refine ⟨?_, Abelianization.commutator_subset_ker _, ⟨m, fun x => ?_⟩, fun w hw => ?_⟩
      · have hc : Continuous (f m) := by
          have : Continuous fun x : D.K.G => PadicInt.toZModPow (p := p) m (Multiplicative.toAdd (τ.lam (τ.T'.toCl x))) :=
            (Aux.continuous_red m).comp (continuous_toAdd.comp (τ.lam.continuous.comp τ.T'.toCl.continuous))
          exact this
        exact (isOpen_discrete {1}).preimage hc
      · rw [MonoidHom.mem_ker, map_pow]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · intro x hx
        rw [Subgroup.mem_subgroupOf] at hx
        rw [MonoidHom.mem_ker]
        by_cases h' : w ∈ τ.T'.set
        ·
          obtain ⟨h, hh⟩ := c3_orbit w
          obtain ⟨v, hv⟩ : ∃ v : D.K.Prime, Quotient.mk'' w = v := ⟨_, rfl⟩
          rw [hv] at hh
          have m1 : v ∈ ({τ.q.1} : Finset D.K.Prime) := by
            rw [← τ.new]
            refine Finset.mem_sdiff.2 ⟨(τ.T'.mem_primes).2 ?_, fun m2 => hw ?_⟩
            · rw [← hh]; exact τ.T'.isLevel.1.1 _ h.2 _ h'
            · have := (τ.T.mem_primes).1 m2
              rw [← hh] at this
              simpa using τ.T.isLevel.1.1 _ (h⁻¹).2 _ this
          rw [Finset.mem_singleton] at m1
          rw [m1] at hh
          have xi : (h : 𝔾 p) * x * (h : 𝔾 p)⁻¹ ∈ τ.q.1.place.I := by
            rw [← hh, Place.Aux.mem_I_smul]; simpa [mul_assoc] using hx
          have t := τ.tame.unr _ rfl (h * x * h⁻¹) xi
          have : τ.lam (τ.T'.toCl x) = 1 := by
            simpa [map_mul, map_inv, mul_comm, mul_assoc] using t
          simp [f, this]
        · have : x ∈ clKer D.K.G τ.T'.set := by
            refine Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 w h' ?_
            exact (Subgroup.mem_subgroupOf).2 hx
          simp [f, ker1 x this]
    exact hU hg
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  rw [map_zero, ← fapp, key m, toAdd_one]

theorem c3_factor (l : τ.T ≤ τ.T') (ψ : τ.T'.LevelClassGroup →* R) (c : IsCont E.Λ ψ)
    (h : ∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) :
    ∃ ψ' : τ.T.LevelClassGroup →* R, IsCont E.Λ ψ' ∧ ∀ z, ψ z = ψ' ((Cl.map le_rfl l : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) z) := by
  have kill : ∀ g ∈ clKer D.K.G τ.T.set, (ψ.comp τ.T'.toCl.toMonoidHom) g = 1 := fun g hg => by
    change ψ (τ.T'.toCl g) = 1
    rw [h g (c3_lam_clKer τ g hg), show τ.T.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one, Units.val_one, map_one]
  let ψ' : τ.T.LevelClassGroup →* R := QuotientGroup.lift (clKer D.K.G τ.T.set) (ψ.comp τ.T'.toCl.toMonoidHom) kill
  have hψ' : ∀ g, ψ' (τ.T.toCl g) = ψ (τ.T'.toCl g) := fun g => rfl
  let π : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup := Cl.map le_rfl l
  have surj : ∀ z : τ.T'.LevelClassGroup, ∃ g, τ.T'.toCl g = z := fun z => QuotientGroup.mk_surjective (s := clKer D.K.G τ.T'.set) z
  have hfac : ∀ z, ψ z = ψ' (π z) := by
    intro z
    obtain ⟨g, rfl⟩ := surj z
    rw [classGroup_map_toCl τ l, hψ']
  have hopen : IsOpenMap π := by
    intro V hV
    have e : π '' V = (τ.T.toCl : D.K.G → τ.T.LevelClassGroup) '' ((τ.T'.toCl : D.K.G → τ.T'.LevelClassGroup) ⁻¹' V) := by
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨g, rfl⟩ := surj z
        exact ⟨g, hz, (classGroup_map_toCl τ l g).symm⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨_, hg, classGroup_map_toCl τ l g⟩
    rw [e]
    exact QuotientGroup.isOpenMap_coe _ (hV.preimage τ.T'.toCl.continuous)
  refine ⟨ψ', ?_, hfac⟩
  obtain ⟨N, fg, mem, loc⟩ := c
  refine ⟨N, fg, fun t => ?_, fun n t => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := clKer D.K.G τ.T.set) t
    exact (hψ' g).symm ▸ mem _
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := clKer D.K.G τ.T.set) t
    have e0 : π (τ.T'.toCl g) = τ.T.toCl g := classGroup_map_toCl τ l g
    have := hopen.nhds_le (τ.T'.toCl g) (Filter.image_mem_map (loc n (τ.T'.toCl g)))
    rw [e0] at this
    change ∀ᶠ t' in nhds (τ.T.toCl g), ψ' t' - ψ' (τ.T.toCl g) ∈ _
    filter_upwards [this] with t' ⟨z, hz, ez⟩
    rw [← ez, ← hfac, hψ']
    exact hz

theorem c3_phi_euler (y : Tay E B R) {ρ : MatRep D.K.G (Fin (n + 1)) B} {x : D.K.G → Mat n R}
    (e : ∀ g, (ρ g).map y.f = k.rep x g) (ψ' : τ.T.LevelClassGroup →* R) (φ : MC.𝔸 B τ.T.LevelClassGroup →+* R ⊗[E.κ] E.W)
    (hb : ∀ b : B, φ (algebraMap B _ b) = y.f b ⊗ₜ 1) (hg : ∀ g, φ (Iwasawa.of _ g) = ψ' g ⊗ₜ 1)
    (root : (x (frob τ.q.1) - 1).charpoly.IsRoot (ψ' (τ.T.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) - 1)) :
    φ (MC.euler ρ τ.T τ.T') = 0 := by
  have hq : τ.q.1 ∈ τ.T'.primes \ τ.T.primes := by rw [τ.new]; exact Finset.mem_singleton_self _
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
  have deep : Place.IsDeep D.K.G τ.q.1.place :=
    τ.le'.deep _ ((τ.T'.mem_primes).1 h1) (fun m => h2 ((τ.T.mem_primes).2 m))
  have eps1 : D.K.ε (frob τ.q.1) = 1 := by
    have m : ((frob τ.q.1 : D.K.G) : 𝔾 p) ∈ τ.q.1.place.D ⊓ D.K.G := ⟨frob_mem τ.q.1, (frob τ.q.1).2⟩
    exact deep.2 m
  set b := ψ' (τ.T.toCl (frob τ.q.1)) with hbdef
  have hM : (φ.comp (MC.inc B τ.T.LevelClassGroup)).mapMatrix (1 - MC.universalTwist D.K.ε τ.T.toCl.toMonoidHom ρ (frob τ.q.1)) =
      (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[E.κ] E.W).mapMatrix (1 - b • (ρ (frob τ.q.1)).map y.f) := by
    rw [map_sub, map_one, map_sub, map_one]
    congr 1
    ext i j
    simp [MC.universalTwist, MatRep.twist, eps1, hg, MC.inc]
    rw [← IsScalarTower.algebraMap_apply, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hR : (1 - b • (ρ (frob τ.q.1)).map y.f).det = 0 := by
    rw [e]
    cases hd : k.dual
    · have ab : ψ' (τ.T.toCl (frob τ.q.1)⁻¹) * b = 1 := by
        rw [hbdef, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
      simp only [hd] at root
      simpa [Kind.rep, hd] using det_one_sub_eq_zero _ root ab
    · simp only [hd, if_true] at root
      have hx : ∀ g, x g = ((ρ g⁻¹).map y.f)ᵀ := fun g => by
        have := e g⁻¹
        simp only [Kind.rep, hd, if_true, inv_inv] at this
        rw [this, Matrix.transpose_transpose]
      have NM : x (frob τ.q.1)⁻¹ * x (frob τ.q.1) = 1 := by
        rw [hx, hx, inv_inv, ← Matrix.transpose_mul, ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
      simpa [Kind.rep, hd] using det_one_sub_transpose_eq_zero _ _ root NM
  change (φ.comp (MC.inc B τ.T.LevelClassGroup)) (MC.eul _ τ.T τ.T') = 0
  rw [MC.eul, τ.new, Finset.prod_singleton, RingHom.map_det, hM, ← RingHom.map_det, hR, map_zero]

theorem c3_integ_twist {α : E.Λ} (y : Tay E B R) [IsLocalHom y.pt] {ρ : MatRep D.K.G (Fin (n + 1)) B}
    (h : MC.Small τ.T ρ) {x : D.K.G → Mat n R} (e : ∀ g, (ρ g).map y.f = k.rep x g)
    (ts : IsCont E.Λ (τ.twist χ (x (frob τ.q.1) - 1).charpoly α) ∧
      (∀ g, τ.lam (τ.T'.toCl g) = 1 → τ.twist χ (x (frob τ.q.1) - 1).charpoly α (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
      let a := τ.twist χ (x (frob τ.q.1) - 1).charpoly α (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); ((x (frob τ.q.1) - 1).charpoly).IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α) :
    integ (y.f ∘ meas (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')) (τ.twist χ (x (frob τ.q.1) - 1).charpoly α) = 0 := by
  obtain ⟨c, hl, hroot, -⟩ := ts
  have l : τ.T ≤ τ.T' := τ.le'.le
  obtain ⟨ψ', c', hψ⟩ := c3_factor τ l _ c hl
  obtain ⟨φ, hφ, hb, hg⟩ := exists_ringHom (p := p) y c'
  obtain ⟨u, -, hd⟩ := MC.Xi_down D.B k.t ((algebraMap O B).comp k.j) h l
  have key := IntegralPushforward.integ_push' (p := p) y c' (Cl.map le_rfl l : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T') 1
  simp only [map_one, one_mul] at key
  have ef : (τ.twist χ (x (frob τ.q.1) - 1).charpoly α : τ.T'.LevelClassGroup → R) = fun z => ψ' ((Cl.map le_rfl l : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) z) := funext hψ
  rw [ef, ← key, hφ]
  change φ (MC.down l _) = 0
  rw [hd, map_mul, c3_phi_euler τ y e ψ' φ hb hg (by simpa [hψ, classGroup_map_toCl τ l] using hroot), zero_mul]

theorem c3_ratio_congr {θ θ' : Meas R τ.T'.LevelClassGroup} {Q : Polynomial R} {α : E.Λ} {u : R ⊗[E.κ] E.W} (hu : IsUnit u)
    (h : ∀ ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p], τ.der χ θ' Q α ξ = u * τ.der χ θ Q α ξ) :
    τ.ratio χ θ' Q α = τ.ratio χ θ Q α := by
  obtain ⟨v, rfl⟩ := hu
  unfold Line.ratio
  rw [h, h, Ring.mul_inverse_rev' (Commute.all _ _), Ring.inverse_unit]
  calc (v : R ⊗[E.κ] E.W) * τ.der χ θ Q α τ.ξ * (Ring.inverse (τ.der χ θ Q α τ.lam) * ↑v⁻¹)
      = τ.der χ θ Q α τ.ξ * Ring.inverse (τ.der χ θ Q α τ.lam) * (↑v * ↑v⁻¹) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

theorem c3_Xi_spec (y : Tay E B R) [IsLocalHom y.pt] {ρ : MatRep D.K.G (Fin (n + 1)) B}
    (h : MC.Small τ.T ρ) {x : D.K.G → Mat n R} (e : ∀ g, (ρ g).map y.f = k.rep x g) :
    ∃ (B₀ : Type) (_ : CommRing B₀) (_ : IsCNL B₀) (_ : PComplete p B₀) (_ : Algebra E.Λ B₀) (i : B₀ →ₐ[E.Λ] R)
      (y₀ : MatRep D.K.G (Fin (n + 1)) B₀), Module.Finite E.Λ B₀ ∧ MC.Small τ.T' y₀ ∧ (∀ g, (y₀ g).map i = k.rep x g) ∧
      k.KuriharaMeasure τ.T' x = i ∘ meas (MC.Xi D.B k.t ((algebraMap E.Λ B₀).comp ((algebraMap O E.Λ).comp k.j)) y₀ τ.T') := by
  have bd : Lat.Bdd (fun b : B => y.f b) (fun b => y.pt b) := ⟨y.res, y.fin⟩
  obtain ⟨B', fin, cnl, loc, memA, -, unit, -⟩ := bd.ring bd
  haveI := cnl
  haveI := loc
  haveI : PComplete p B' := .of_mem (maximalIdeal _) (by simpa using map_nonunit (algebraMap O B') _ (IsScal.p_mem (p := p)))
  let f' : B →+* B' := y.f.toRingHom.codRestrict B'.toSubsemiring memA
  haveI : IsLocalHom f' := ⟨fun b hb => by
    have := (unit (f' b) (y.pt b) (y.res b)).1 hb
    exact isUnit_of_map_unit y.pt b this⟩
  have sm : MC.Small τ.T' (ρ.map f') := (h.map f').mono τ.le'.le
  have hmap : ∀ g, ((ρ.map f') g).map B'.val = k.rep x g := fun g => by
    rw [← e g]
    ext i j
    rfl
  have ex : ∃ θ, ∃ (B₀ : Type) (_ : CommRing B₀) (_ : IsCNL B₀) (_ : PComplete p B₀) (_ : Algebra E.Λ B₀) (i : B₀ →ₐ[E.Λ] R)
      (y₀ : MatRep D.K.G (Fin (n + 1)) B₀), Module.Finite E.Λ B₀ ∧ MC.Small τ.T' y₀ ∧ (∀ g, (y₀ g).map i = k.rep x g) ∧
      θ = i ∘ meas (MC.Xi D.B k.t ((algebraMap E.Λ B₀).comp ((algebraMap O E.Λ).comp k.j)) y₀ τ.T') :=
    ⟨_, B', inferInstance, cnl, inferInstance, inferInstance, B'.val, ρ.map f', fin, sm, hmap, rfl⟩
  have := Classical.epsilon_spec ex
  obtain ⟨B₀, i1, i2, i3, i4, i, y₀, h1, h2, h3, h4⟩ := this
  exact ⟨B₀, i1, i2, i3, i4, i, y₀, h1, h2, h3, h4⟩

end ArtinAllFieldsProofs.KuranishiAtP
