import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Kurihara
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {n : ℕ}
  {k : Kind O D} (τ : Line k S) {B B' : Type} [CommRing B] [CommRing B']
open scoped MC

theorem q_mem : τ.q.1 ∈ τ.T'.primes ∧ τ.q.1 ∉ τ.T.primes := Finset.mem_sdiff.1 (τ.new ▸ Finset.mem_singleton_self _)
theorem ε_frob : D.K.ε (frob τ.q.1) = 1 :=
  (τ.le'.deep _ (τ.T'.mem_primes.1 (q_mem τ).1) (mt τ.T.mem_primes.2 (q_mem τ).2)).2 ⟨frob_mem _, (frob τ.q.1).2⟩

theorem has_lam : τ.T.Has (τ.lam.comp τ.T'.toCl).toMonoidHom := by
  refine (τ.T.has_iff_continuous _).2 ⟨(τ.lam.comp τ.T'.toCl).continuous, fun w hw g hg => ?_⟩
  by_cases m : w ∈ τ.T'
  · have : D.K.prime w = τ.q.1 := Finset.mem_singleton.1 (τ.new ▸ by simp [m, hw])
    obtain ⟨a, ha, rfl⟩ := D.K.prime_eq_iff.1 (this.trans (D.K.prime_place _).symm)
    have := τ.tame.unr _ rfl (⟨a, ha⟩⁻¹ * g * ⟨a, ha⟩) (by first | exact Place.mem_I_smul.1 hg | exact Place.mem_smul_I.1 hg)
    simp only [map_mul, map_inv, inv_mul_cancel_comm] at this; exact this
  · exact ((τ.T'.has_iff_continuous (τ.lam.comp τ.T'.toCl).toMonoidHom).1 fun g h =>
      (congrArg τ.lam ((QuotientGroup.eq_one_iff g).2 h)).trans (map_one _)).2 w m g hg

def elt : D.K.G := if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹

theorem aeval_charpoly [Algebra B B'] (M : Mat n B) (Y : B') : Polynomial.aeval (Y - 1) (M - 1).charpoly = (Y • 1 - (algebraMap B B').mapMatrix M).det := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← RingHom.mapMatrix_apply, map_sub, map_sub, map_one, map_one,
    sub_sub_sub_cancel_right, Matrix.smul_one_eq_diagonal]; rfl

theorem det_aux [Algebra B B'] {G : Type} [Group G] (x : MatRep G (Fin (n + 1)) B) (Y : G →* B') (g) :
    (if k.dual then algebraMap B B' ((x g - 1).charpoly.eval (-1)) else Y g⁻¹ ^ (n + 1)) * (1 - Y g • (algebraMap B B').mapMatrix (k.rep x g)).det =
      Polynomial.aeval (Y (if k.dual then g else g⁻¹) - 1) (x g - 1).charpoly := by
  rw [aeval_charpoly, Kind.rep]
  split_ifs
  · rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_neg, map_one, ← zero_sub, aeval_charpoly, ← Matrix.det_transpose (1 - _), ← Matrix.det_mul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, show ((algebraMap B B').mapMatrix (x g⁻¹)ᵀ)ᵀ = (algebraMap B B').mapMatrix (x g⁻¹) from rfl,
      zero_smul, zero_sub, neg_mul, mul_sub, neg_sub, mul_smul_comm, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]
  · have := Matrix.det_smul (1 - Y g • (algebraMap B B').mapMatrix (x g)) (Y g⁻¹)
    rw [smul_sub, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, Fintype.card_fin] at this
    exact this.symm

variable [IsCNL B] [IsCNL B'] {G : Type} [CommGroup G] [TopologicalSpace G] (f : B →+* B') [IsLocalHom f]

theorem meas_amap_eq_comp (θ : MC.𝔸 B G) : meas (MC.measureRingMap f θ) = f ∘ meas θ := funext fun _ => by
  simp only [meas, MC.co, MC.measureRingMap, Iwasawa.coeff_proj_mapCoeff, MC.𝕆.coeff_map, Function.comp_apply]
theorem meas_inj {a b : MC.𝔸 B G} (h : meas a = meas b) : a = b :=
  Iwasawa.ext_coeff fun U q => QuotientGroup.induction_on q fun g => MC.𝕆.ext fun k => congrFun h (U, g, k)
theorem amap_algebraMap₂ (a : B) : MC.measureRingMap f (algebraMap B (MC.𝔸 B G) a) = algebraMap _ _ (f a) := by
  rw [IsScalarTower.algebraMap_apply B (MC.𝕆 B), IsScalarTower.algebraMap_apply B' (MC.𝕆 B'), MC.measureRingMap, Iwasawa.mapCoeff_algebraMap, ← MC.𝕆.of_C, MC.𝕆.map_of]; simp
theorem amap_iwasawa_of (g : G) : MC.measureRingMap f (Iwasawa.of _ g) = Iwasawa.of _ g := by simp [MC.measureRingMap]

variable [PComplete p B] [PComplete p B']

theorem inc_mapMatrix_utw [IsFiniteZpModule p G] {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ (Fin (n + 1)) B) {g} (h : ε g = 1) :
    (MC.inc B G).mapMatrix (MC.universalTwist ε π x g) = Iwasawa.of (MC.𝕆 B) (π g) • (algebraMap B (MC.𝔸 B G)).mapMatrix (x g) := Matrix.ext fun i j => by
  have : MC.universalTwist ε π x g i j = Iwasawa.of _ (π g) * algebraMap (PowerSeries B) (MC.𝕀 B G) (MC.onePow B (MC.unitLog₂ (ε g)) * algebraMap B _ (x g i j)) := rfl
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [this, h, map_one, map_one, Units.val_one, one_mul, map_mul, MC.inc, Iwasawa.mapCoeff_algebraMap, PowerSeries.algebraMap_eq, MC.𝕆.of_C, Iwasawa.mapCoeff_of,
    ← IsScalarTower.algebraMap_apply]

theorem low_toCl (g) : (Cl.map le_rfl τ.le'.le : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) (τ.T'.toCl g) = τ.T.toCl g := congrArg τ.T.toCl (Subtype.ext (by simp))

theorem euler_eq (x : MatRep D.K.G (Fin (n + 1)) B) :
    MC.euler x τ.T τ.T' = (1 - Iwasawa.of (MC.𝕆 B) (τ.T.toCl (frob τ.q.1)) • (algebraMap B (MC.𝔸 B τ.T.LevelClassGroup)).mapMatrix (x (frob τ.q.1))).det := by
  rw [MC.euler, MC.eul, τ.new, Finset.prod_singleton, RingHom.map_det, map_sub, map_one, inc_mapMatrix_utw _ _ _ (ε_frob τ)]; rfl

theorem dvd_of_euler (inj : Function.Injective f) {x y : MatRep D.K.G (Fin (n + 1)) B'} (hy : ∀ g, y g = k.rep x g) {Q : Polynomial B}
    (hQ : Q.map f = (x (frob τ.q.1) - 1).charpoly) {a b : MC.𝔸 B τ.T.LevelClassGroup} (h : MC.measureRingMap f a = MC.euler y τ.T τ.T' * MC.measureRingMap f b) :
    Polynomial.aeval (Iwasawa.of (MC.𝕆 B) (τ.T.toCl (elt τ)) - 1) Q ∣ a := by
  have ev : f (Q.eval (-1)) = (x (frob τ.q.1) - 1).charpoly.eval (-1) := by rw [← hQ, ← Polynomial.eval_map_apply]; simp
  have u : IsUnit (if k.dual then algebraMap B (MC.𝔸 B τ.T.LevelClassGroup) (Q.eval (-1)) else Iwasawa.of _ (τ.T.toCl (frob τ.q.1)⁻¹) ^ (n + 1)) := by
    split_ifs
    · refine .map _ (.of_map f _ ?_)
      rw [ev, ← Polynomial.coe_aeval_eq_eval, ← zero_sub, aeval_charpoly, zero_smul, zero_sub, ← Matrix.isUnit_iff_isUnit_det]
      exact (((Group.isUnit _).map x).map _).neg
    · exact ((Group.isUnit _).map _).pow _
  refine u.dvd_mul_left.1 ⟨b, meas_inj (inj.comp_left ?_)⟩
  simp only [← meas_amap_eq_comp]
  rw [map_mul, map_mul, h, ← mul_assoc, euler_eq, hy, apply_ite (MC.measureRingMap f), amap_algebraMap₂, ev, map_pow, amap_iwasawa_of,
    Polynomial.map_aeval_eq_aeval_map (φ := f) (RingHom.ext fun a => (amap_algebraMap₂ f a).symm), hQ, map_sub, map_one, amap_iwasawa_of]
  exact congrArg (meas <| · * _) (det_aux x ((Iwasawa.of (MC.𝕆 B')).comp τ.T.toCl.toMonoidHom) _)

variable [Algebra O B] {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt]

theorem exists_low {χ α} {Q : Polynomial R} (sm : Line.IsSmall χ) (s : Simple Q α) :
    ∃ ψ : τ.T.LevelClassGroup →* R, IsCont E.Λ ψ ∧ ∀ g, ψ ((Cl.map le_rfl τ.le'.le : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) g) = τ.twist χ Q α g := by
  obtain ⟨⟨M, fg, mem, ct⟩, h, -⟩ := (τ.twist_eq_iff sm s _).1 rfl
  set π : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup := Cl.map le_rfl τ.le'.le
  have su : Function.Surjective π := fun c => ⟨τ.T'.toCl (τ.T.out c), (low_toCl τ _).trans (τ.T.toCl_out c)⟩
  obtain ⟨ψ, e⟩ : ∃ ψ : τ.T.LevelClassGroup →* R, ∀ g, ψ (π g) = τ.twist χ Q α g := by
    refine ⟨(Units.coeHom _).comp (π.toMonoidHom.liftOfSurjective su ⟨(τ.twist χ Q α).toHomUnits, fun c m => Units.ext ?_⟩), fun g =>
      congrArg Units.val (π.toMonoidHom.liftOfRightInverse_comp_apply ..)⟩
    obtain ⟨g, rfl⟩ : ∃ g, τ.T'.toCl g = c := ⟨_, τ.T'.toCl_out c⟩
    have m : τ.T.toCl g = 1 := (low_toCl τ g).symm.trans m
    simpa [m] using h g ((τ.T.desc_toCl (has_lam τ) g).symm.trans (by rw [m, map_one]))
  refine ⟨ψ, ⟨M, fg, su.forall.2 fun g => e g ▸ mem g, fun n => su.forall.2 fun g => ?_⟩, e⟩
  rw [← (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := π) ((map_continuous π).isClosedMap.isQuotientMap (map_continuous π) su)).map_nhds_eq, eventually_map]
  simpa only [e] using ct n g

theorem integ_eq_zero {Q : Polynomial B} {θ : MC.𝔸 B τ.T'.LevelClassGroup} (h : Polynomial.aeval (Iwasawa.of (MC.𝕆 B) (τ.T.toCl (elt τ)) - 1) Q ∣ MC.down τ.le'.le θ)
    {χ α} (sm : Line.IsSmall χ) (s : Simple (Q.map y.f.toRingHom) α) : integ (y.f ∘ meas θ) (τ.twist χ (Q.map y.f.toRingHom) α) = 0 := by
  obtain ⟨ψ, c, e⟩ := exists_low τ sm s
  obtain ⟨φ, hφ, alg, of, -⟩ := y.exists_ev (p := p) c
  have r : (Q.map y.f.toRingHom).eval (ψ (τ.T.toCl (elt τ)) - 1) = 0 := by
    have := ((τ.twist_eq_iff sm s _).1 rfl).2.2.1
    rwa [← e, low_toCl] at this
  have := y.integ_push (p := p) c (Cl.map le_rfl τ.le'.le : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup) θ 1
  simp only [map_one, one_mul, e] at this
  refine this.symm.trans ((hφ _).trans (eq_zero_of_zero_dvd (dvd_trans (dvd_of_eq ?_) (map_dvd φ h))))
  rw [Polynomial.map_aeval_eq_aeval_map (φ := y.f.toRingHom) (RingHom.ext fun a => (alg a).symm), map_sub, map_one, of, ← (algebraMap R (R ⊗[E.κ] E.W)).map_zero, ← r,
    ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_sub, map_one]; rfl

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
