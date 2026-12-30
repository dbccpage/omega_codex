import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.DualCocycleLocal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]
variable [IsLocalRing R]

theorem solution_eq_one_on_inertia_of_not_mem_base_level {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hSA : D.IsLevel A.set S) [Finite R]
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (v : TamePrime D.K) (hv : v.1 ∈ S.primes) (hv0 : v.1 ∉ S₀.1.primes) :
    ∀ g : D.K.G, ↑g ∈ v.1.place.I → P.x g = 1 := by
  obtain ⟨hdeep, hDK⟩ := deep_tame hSA v hv
  have hI : v.1.place.I ≤ D.K.G := (Place.I_le_D _).trans hDK
  have hτ := tau_isTau v hI
  have h1 := x_one hP.rep
  let Hs : Subgroup (𝔾 p) :=
    { carrier := {g | ∃ hg : g ∈ D.K.G, P.x ⟨g, hg⟩ = 1}
      one_mem' := ⟨one_mem _, h1⟩
      mul_mem' := by
        rintro a b ⟨ha, hxa⟩ ⟨hb, hxb⟩
        refine ⟨mul_mem ha hb, ?_⟩
        have := hP.rep.mul ⟨a, ha⟩ ⟨b, hb⟩
        rw [hxa, hxb, Matrix.one_mul] at this; exact this
      inv_mem' := by
        rintro a ⟨ha, hxa⟩
        refine ⟨inv_mem ha, ?_⟩
        have := hP.rep.mul ⟨a, ha⟩⁻¹ ⟨a, ha⟩
        rw [inv_mul_cancel, h1, hxa, Matrix.mul_one] at this; exact this.symm }
  have hC : IsClosed {g : D.K.G | P.x g = 1} := (isLocallyConstant_of_isCont hP.rep.cont).isClosed_fiber 1
  have hK : IsClosed ((D.K.G : Subgroup (𝔾 p)) : Set (𝔾 p)) := D.K.K.isClosed
  have hHs : IsClosed (Hs : Set (𝔾 p)) := by
    have : (Hs : Set (𝔾 p)) = Subtype.val '' {g : D.K.G | P.x g = 1} := by
      ext g; constructor
      · rintro ⟨hg, hxg⟩; exact ⟨⟨g, hg⟩, hxg, rfl⟩
      · rintro ⟨g', hxg, rfl⟩; exact ⟨g'.2, hxg⟩
    rw [this]; exact hK.isClosedMap_subtype_val _ hC
  have hτH : ((tau v.1 : D.K.G) : 𝔾 p) ∈ Hs := ⟨(tau v.1).2, x_tau_one hP v (hη v hv hv0)⟩
  have hle := Place.IsTau.I_le (K := D.K.K) hdeep.1 hτ hHs hτH
  intro g hg
  obtain ⟨_, hxg⟩ := hle (Subgroup.mem_inf.2 ⟨hg, g.2⟩)
  exact hxg

theorem frob_isFrob (v : F.Prime) : Place.IsFrob F.G v.place ((frob v : F.G) : 𝔾 p) := by
  have hex : ∃ g : F.G, Place.IsFrob F.G v.place ↑g := by
    obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K v.place
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  unfold frob
  exact Classical.epsilon_spec hex

theorem eq_zero_of_dualTraceZeroAdjointRep_eq_zero {x : F.G → Mat n R} (h : IsLift x) (g : F.G) {z : M0D p n R} (hz : dualTraceZeroAdjointRep p h g z = 0) : z = 0 := by
  have : dualTraceZeroAdjointRep p h g⁻¹ (dualTraceZeroAdjointRep p h g z) = z := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, hz, map_zero]

theorem traceZeroAdjointRep_apply_of_eq_one {x : F.G → Mat n R} (h : IsLift x) (g : F.G) (hg : x g = 1) (hg' : x g⁻¹ = 1) (M : M0 n R) :
    traceZeroAdjointRep h g M = M := Subtype.ext (by
  show x g * M.1 * x g⁻¹ = M.1
  rw [hg, hg', Matrix.one_mul, Matrix.mul_one])

theorem dualTraceZeroAdjointRep_apply_of_eq_one {x : F.G → Mat n R} (h : IsLift x) (g : F.G) (hg : x g = 1) (hg' : x g⁻¹ = 1) (z : M0D p n R) :
    dualTraceZeroAdjointRep p h g z = z := by
  ext M
  show z (adHom x h.mul (x_one h) g⁻¹ M) = z M
  congr 1
  apply Subtype.ext
  show x g⁻¹ * M.1 * x g⁻¹⁻¹ = M.1
  rw [inv_inv, hg, hg', Matrix.one_mul, Matrix.mul_one]

theorem y_tau_zero {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hSA : D.IsLevel A.set S)
    (hN : ¬ p ∣ n + 1) [Finite R] (hp : (p : R) = 0)
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (y : D.K.G → M0D p n R) (hy : y ∈ Z1S (dualTraceZeroAdjointRep p hP.rep) S.set)
    (ho : ∀ i : LevelPrime S, ∀ X ∈ SelmerLocalCondition₂ P hP.rep i, pair (pl i) (evB p n R) X y = 0)
    (v : TamePrime D.K) (hv : v.1 ∈ S.primes) (hv0 : v.1 ∉ S₀.1.primes) : y (tau v.1) = 0 := by
  obtain ⟨hdeep, hDK⟩ := deep_tame hSA v hv
  have hI : v.1.place.I ≤ D.K.G := (Place.I_le_D _).trans hDK
  have hτ := tau_isTau v hI
  have hx := solution_eq_one_on_inertia_of_not_mem_base_level S₀ hSA P hP hη v hv hv0
  have hpM : ∀ M : M0 n R, p ^ 1 • M = 0 := fun M => Subtype.ext (by
    show (p ^ 1 • M).1 = 0
    rw [AddSubgroup.coe_nsmul, pow_one, ← Nat.cast_smul_eq_nsmul R, hp, zero_smul])
  have hmod : IsModOf (p ^ 1) (traceZeroAdjointRep hP.rep) v.1.place.D v.1.place.I :=
    ⟨smooth_of_isOpen fun m => isOpen_stabilizer_traceZeroAdjointRep hP.rep m, hpM, fun g hg M =>
      traceZeroAdjointRep_apply_of_eq_one hP.rep g (hx g (Subgroup.mem_inf.1 hg).2) (hx g⁻¹ (by simpa using (Subgroup.mem_inf.1 hg).2)) M⟩
  have hKH : D.K.G ⊓ v.1.place.D = v.1.place.D ⊓ ↑D.K.K := inf_comm _ _
  have hφ := frob_isFrob v.1
  have hτI : ((tau v.1 : D.K.G) : 𝔾 p) ∈ v.1.place.I := (Subgroup.mem_inf.1 hτ.1).1
  have hτD : ((tau v.1 : D.K.G) : 𝔾 p) ∈ v.1.place.D := Place.I_le_D _ hτI
  have hxτ : P.x (tau v.1) = 1 := hx _ hτI
  have hq : (⟨v.1.place, tau v.1, frob v.1⟩ : Marked p).IsDeep D.K.G := ⟨⟨hdeep.1, hτ, hφ⟩, hdeep⟩
  have hyD : y ∈ Z1 (dualTraceZeroAdjointRep p hP.rep) v.1.place.D := Z1_anti le_top hy.1
  have key : ∀ N : M0 n R, evB p n R N (dualTraceZeroAdjointRep p hP.rep (frob v.1) (y (tau v.1))) = 0 := by
    intro N
    obtain ⟨X, hXZ, hX0, hXφ⟩ := exists_unramified_cocycle_frobenius_eq (L := D.K.K) hKH hφ hmod N
    have hXτ : X (tau v.1) = 0 := hX0 _ ⟨hτD, hτI⟩
    have hXL : X ∈ SelmerLocalCondition₂ P hP.rep ⟨v.1, hv⟩ := by
      unfold SelmerLocalCondition₂
      rw [dif_neg v.2]
      refine ⟨hXZ, 0, 0, 0, ?_⟩
      have h0 : P.η ⟨v.1, v.2⟩ = 0 := hη v hv hv0
      simp [tameRel, chartLin, hXτ, h0]
    have hpair := ho ⟨v.1, hv⟩ X hXL
    have hd := pair_deep (K := D.K.K) (isDual hp hP.rep).toIsPairing hq hI hXZ hyD (τ := tau v.1) (φ := frob v.1) rfl rfl
    have hpl : pl (⟨v.1, hv⟩ : LevelPrime S) = v.1.place := rfl
    rw [← hpl, hpair, map_zero, hXτ, hXφ, map_zero, AddMonoidHom.zero_apply, zero_sub, eq_comm, neg_eq_zero] at hd
    exact hd
  have h2 : dualTraceZeroAdjointRep p hP.rep (frob v.1) (y (tau v.1)) = 0 := by
    ext N; exact key N
  exact eq_zero_of_dualTraceZeroAdjointRep_eq_zero hP.rep _ h2

theorem y_locConst {x : F.G → Mat n R} (h : IsLift x) {y : F.G → M0D p n R} (hy : y ∈ Z1 (dualTraceZeroAdjointRep p h) ⊤) :
    IsLocallyConstant y := by
  obtain ⟨⟨U, hU⟩, _⟩ := hy
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hopen : IsOpen {b : F.G | ((a : 𝔾 p)⁻¹ * (b : 𝔾 p)) ∈ (U : Set (𝔾 p))} :=
    U.isOpen.preimage ((continuous_const.mul continuous_subtype_val))
  have hmem : a ∈ {b : F.G | ((a : 𝔾 p)⁻¹ * (b : 𝔾 p)) ∈ (U : Set (𝔾 p))} := by
    show (a : 𝔾 p)⁻¹ * (a : 𝔾 p) ∈ (U : Set (𝔾 p)); rw [inv_mul_cancel]; exact U.one_mem'
  filter_upwards [hopen.mem_nhds hmem] with b hb
  have := hU a (a⁻¹ * b) trivial trivial (by simpa using hb)
  rwa [mul_inv_cancel_left] at this

theorem y_inertia_zero {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hSA : D.IsLevel A.set S)
    (hN : ¬ p ∣ n + 1) [Finite R] (hp : (p : R) = 0)
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (y : D.K.G → M0D p n R) (hy : y ∈ Z1S (dualTraceZeroAdjointRep p hP.rep) S.set)
    (ho : ∀ i : LevelPrime S, ∀ X ∈ SelmerLocalCondition₂ P hP.rep i, pair (pl i) (evB p n R) X y = 0)
    (v : TamePrime D.K) (hv : v.1 ∈ S.primes) (hv0 : v.1 ∉ S₀.1.primes) :
    ∀ g : D.K.G, ↑g ∈ v.1.place.I → y g = 0 := by
  obtain ⟨hdeep, hDK⟩ := deep_tame hSA v hv
  have hI : v.1.place.I ≤ D.K.G := (Place.I_le_D _).trans hDK
  have hτ := tau_isTau v hI
  have hx := solution_eq_one_on_inertia_of_not_mem_base_level S₀ hSA P hP hη v hv hv0
  have hyt := y_tau_zero S₀ hSA hN hp P hP hη y hy ho v hv hv0
  have h1 := x_one hP.rep
  obtain ⟨⟨hsm, hcoc⟩, _⟩ := hy
  have hy1 : y 1 = 0 := by
    have := hcoc 1 1 trivial trivial
    rw [one_mul, map_one, Module.End.one_apply] at this
    exact (add_eq_left.1 this.symm)
  let Hs : Subgroup (𝔾 p) :=
    { carrier := {g | ∃ hg : g ∈ D.K.G, P.x ⟨g, hg⟩ = 1 ∧ y ⟨g, hg⟩ = 0}
      one_mem' := ⟨one_mem _, h1, hy1⟩
      mul_mem' := by
        rintro a b ⟨ha, hxa, hya⟩ ⟨hb, hxb, hyb⟩
        refine ⟨mul_mem ha hb, ?_, ?_⟩
        · have := hP.rep.mul ⟨a, ha⟩ ⟨b, hb⟩
          rw [hxa, hxb, Matrix.one_mul] at this; exact this
        · have := hcoc ⟨a, ha⟩ ⟨b, hb⟩ trivial trivial
          rw [hya, hyb, map_zero, add_zero] at this; exact this
      inv_mem' := by
        rintro a ⟨ha, hxa, hya⟩
        refine ⟨inv_mem ha, ?_, ?_⟩
        · have := hP.rep.mul ⟨a, ha⟩⁻¹ ⟨a, ha⟩
          rw [inv_mul_cancel, h1, hxa, Matrix.mul_one] at this; exact this.symm
        · have := hcoc ⟨a, ha⟩⁻¹ ⟨a, ha⟩ trivial trivial
          rw [inv_mul_cancel, hy1, hya, map_zero, add_zero] at this; exact this.symm }
  have hC : IsClosed {g : D.K.G | P.x g = 1 ∧ y g = 0} :=
    ((isLocallyConstant_of_isCont hP.rep.cont).isClosed_fiber 1).inter
      ((y_locConst hP.rep ⟨hsm, hcoc⟩).isClosed_fiber 0)
  have hK : IsClosed ((D.K.G : Subgroup (𝔾 p)) : Set (𝔾 p)) := D.K.K.isClosed
  have hHs : IsClosed (Hs : Set (𝔾 p)) := by
    have : (Hs : Set (𝔾 p)) = Subtype.val '' {g : D.K.G | P.x g = 1 ∧ y g = 0} := by
      ext g; constructor
      · rintro ⟨hg, hxg, hyg⟩; exact ⟨⟨g, hg⟩, ⟨hxg, hyg⟩, rfl⟩
      · rintro ⟨g', ⟨hxg, hyg⟩, rfl⟩; exact ⟨g'.2, hxg, hyg⟩
    rw [this]; exact hK.isClosedMap_subtype_val _ hC
  have hτH : ((tau v.1 : D.K.G) : 𝔾 p) ∈ Hs := ⟨(tau v.1).2, hx _ (Subgroup.mem_inf.1 hτ.1).1, hyt⟩
  have hle := Place.IsTau.I_le (K := D.K.K) hdeep.1 hτ hHs hτH
  intro g hg
  obtain ⟨_, _, hyg⟩ := hle (Subgroup.mem_inf.2 ⟨hg, g.2⟩)
  exact hyg

theorem unram_new {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S)
    (hN : ¬ p ∣ n + 1) [Finite R] (hp : (p : R) = 0)
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (y : D.K.G → M0D p n R) (hy : y ∈ Z1S (dualTraceZeroAdjointRep p hP.rep) S.set)
    (ho : ∀ i : LevelPrime S, ∀ X ∈ SelmerLocalCondition₂ P hP.rep i, pair (pl i) (evB p n R) X y = 0) :
    ∀ w ∈ S.set, w ∉ S₀.1.set → ∀ g : D.K.G, ↑g ∈ w.I → y g = 0 := by
  intro w hw hw0 g hg
  let v : D.K.Prime := Quotient.mk (MulAction.orbitRel D.K.G (Place p)) w
  obtain ⟨k, hk⟩ : v.place ∈ MulAction.orbit D.K.G w :=
    MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel D.K.G (Place p)) w)
  have hk' : (k : 𝔾 p) • w = v.place := hk
  have hvS : v ∈ S.primes := by
    rw [Fld.Lev.mem_primes, ← hk']; exact S.isLevel.stable (k : 𝔾 p) k.2 w hw
  have hvS0 : v ∉ S₀.1.primes := by
    rw [Fld.Lev.mem_primes]
    intro h0
    apply hw0
    have := S₀.1.isLevel.stable ((k : 𝔾 p)⁻¹) (inv_mem k.2) _ h0
    rwa [← hk', smul_smul, inv_mul_cancel, one_smul] at this
  have hvW : ¬ Wild v := fun hW => by
    rw [Fld.Lev.mem_primes] at hvS0
    exact hvS0 (S₀.1.isLevel.pPlaces_subset hW)
  let vt : TamePrime D.K := ⟨v, hvW⟩
  have hcore := y_inertia_zero S₀ hSA hN hp P hP hη y hy ho vt hvS hvS0
  have hx := solution_eq_one_on_inertia_of_not_mem_base_level S₀ hSA P hP hη vt hvS hvS0
  have hh' : ((k * g * k⁻¹ : D.K.G) : 𝔾 p) ∈ v.place.I := by
    rw [← hk']
    show (k : 𝔾 p) * (g : 𝔾 p) * (k : 𝔾 p)⁻¹ ∈ ((k : 𝔾 p) • w).I
    exact Place.conj_mem_I_smul.2 hg
  have hyh : y (k * g * k⁻¹) = 0 := hcore _ hh'
  have hxh : P.x (k * g * k⁻¹) = 1 := hx _ hh'
  have hxh' : P.x (k * g * k⁻¹)⁻¹ = 1 := hx _ (inv_mem hh')
  obtain ⟨⟨_, hcoc⟩, _⟩ := hy
  have h1 := x_one hP.rep
  have hy1 : y 1 = 0 := by
    have := hcoc 1 1 trivial trivial
    rw [one_mul, map_one, Module.End.one_apply] at this
    exact (add_eq_left.1 this.symm)
  have hg_eq : g = k⁻¹ * ((k * g * k⁻¹) * k) := by group
  rw [hg_eq, hcoc _ _ trivial trivial, hcoc _ _ trivial trivial, hyh, zero_add,
    dualTraceZeroAdjointRep_apply_of_eq_one hP.rep _ hxh hxh', ← hcoc _ _ trivial trivial, inv_mul_cancel, hy1]

end ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
