import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.PrincipalCongruenceSubgroups
import Gln.ArtinConjecture.GaloisFields.Families.Statements.LevelSets
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.IrreducibleMonodromyZero
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Matrix
namespace ArtinSoluble.X.D9.PrincipalCongruenceSubgroup₄
open ArtinGaloisProofs.PrincipalSeriesConstituent ArtinGalois.Fam.F8B_lev
variable {x : LocalCorrespondence.LF} {n : ℕ} (C : Fin n → x.Kˣ →* ℂˣ)

def ent (k : Fin n) : borel₂ x.K n →* x.Kˣ := MonoidHom.toHomUnits ⟨⟨(·.1.1 k k), one_apply_eq k⟩, (borel_mul_diag · · k)⟩

def psi : borel₂ x.K n →* ℂ where
  toFun b := ∏ k, C k (ent k b) * (‖(ent k b).1‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)
  map_one' := by simp
  map_mul' _ _ := by simp [Complex.mul_cpow_ofReal_nonneg, Finset.prod_mul_distrib]; ring

theorem psi_apply (b : borel₂ x.K n) : psi C b = ∏ k : Fin n, C k (ent k b) * (‖(ent k b).1‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2) := rfl

theorem psi_eq (b) : psi C b = wt C b.1 := by
  rw [psi_apply, wt]; refine Finset.prod_congr rfl fun k _ => ?_
  rw [show b.1.1 k k = ent k b from rfl]; simp [ArtinGalois.PrincipalSeriesJacquet.cK]

theorem iwasawa (g : x.G n) : ∃ b : borel₂ x.K n, ∃ k ∈ (Rad.of 1 one_pos le_rfl).grp x.K n, g = b * k := by
  obtain ⟨k, m, h⟩ := SymplecticTransfer.exists_upper g n
  have m := SymplecticTransfer.mem_integralGLSubgroup.1 (inv_mem m)
  refine ⟨⟨g * k, fun i j l => h i j l (by omega)⟩, k⁻¹, Rad.mem_grp.2 ⟨m.1, m.2, fun i j => ?_⟩, by simp⟩
  rw [sub_eq_add_neg]; exact Rad.add _ (m.1 i j) ((norm_neg _).trans_le (Rad.one_le i j))

theorem generator {I : Rad} (lt : ¬ I.S 1) (h : ∀ z : x.Kˣ, I.S ‖z.1 - 1‖ → ‖z.1‖ = 1 → ∀ k, C k z = 1) :
    ∃ φ ∈ series (psi C), φ ≠ 0 ∧ (∀ j ∈ I.grp x.K n, R j φ = φ) ∧ ∀ M ≤ series (psi C), (∀ g, R g φ ∈ M) → series (psi C) ≤ M := by
  have one : ∀ b, I.Mem (b.1.1 - 1) → psi C b = 1 := fun b m => by
    rw [psi_apply]; refine Fintype.prod_eq_one _ fun k => ?_
    have m : I.S ‖(ent k b).1 - 1‖ := by simpa [ent] using m k k
    have l := not_le.1 fun o => lt (I.low o m)
    have e : ‖(ent k b).1‖ = 1 := by
      simpa [l.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (l.ne.trans_eq (norm_one (α := x.K)).symm)
    simp [h _ m e, e]
  refine exists_generator (Rad.isCompact ..) iwasawa (I.isOpen ..) (I.isCompact ..) (fun b m => one b m.1) (Rad.contracts lt (fun ε h => ?_) one)
  obtain ⟨z, a, b⟩ := NormedField.exists_norm_lt x.K h
  exact ⟨.mk0 z (norm_pos_iff.1 a), b⟩

structure Onto (σ : LocalCorrespondence.Irr x n) (T : (x.G n → ℂ) →ₗ[ℂ] σ.V) : Prop where
  surj : ∀ y, ∃ f ∈ series (psi C), T f = y
  act : ∀ f ∈ series (psi C), ∀ g, T (R g f) = σ.π g (T f)

theorem exists_irr (hC : ∀ i, IsOpen {z | C i z = 1}) : ∃ σ T, Onto C σ T := by
  have : ∀ᶠ z in 𝓝 1, ∀ i, C i z = 1 := eventually_all.2 fun i => (hC i).mem_nhds (map_one _)
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at this
  obtain ⟨r, r0, h⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 this
  obtain ⟨φ, m, ne, -, gen⟩ := generator C (I := .of (min r (1 / 2)) (by positivity) (by norm_num)) (by norm_num [Rad.of])
    fun z l _ => h (mem_closedBall_iff_norm.2 (le_min_iff.1 l).1)
  obtain ⟨W, _, _, π, T, irr, su, act⟩ := exists_quotient (R.subrepresentation (series (psi C)) fun g _ => R_mem g) (v := ⟨φ, m⟩)
    (fun e => ne (congrArg Subtype.val e)) fun M h w =>
      let ⟨u, a, b⟩ := gen _ (Submodule.map_subtype_le _ M) (fun g => ⟨_, h g, rfl⟩) w.2; Subtype.ext b ▸ a
  obtain ⟨T, rfl⟩ := T.exists_extend
  refine ⟨⟨W, π, su.forall.2 fun f => ?_, irr⟩, T, su.forall.2 fun f => ⟨f.1, f.2, rfl⟩, fun f h g => act g ⟨f, h⟩⟩
  simp only [← act]; exact (f.2.1.comp T).isOpen_fiber _

variable {C} in
theorem Onto.quo {σ T} (h : Onto C σ T) (hC : ∀ i, IsOpen {z | C i z = 1}) : LocalCorrespondence.IsQuotientOfInduced (fun i => chi (C i) (hC i)) 0 σ := by
  let L := (lin n).toLinearMap.compLeft (x.G n)
  have mem : ∀ φ, φ ∈ LocalCorrespondence.Ind (eb n) (fun i => chi (C i) (hC i)) 0 ↔ L φ ∈ series (psi C) := fun φ => (ind_ps C hC φ).trans (and_congr
    ⟨fun o => smooth (o.mem_nhds fun g => by rw [mul_one]), fun o => o {f | ∀ g, f g = L φ g}⟩
    ⟨fun h b g => psi_eq C b ▸ h b g b.2, fun h b g m => psi_eq C ⟨b, m⟩ ▸ h ⟨b, m⟩ g⟩)
  refine ⟨eb n, T ∘ₗ L, monotone_id, Set.eq_univ_of_forall fun y => ?_, fun f m => h.act _ ((mem f).1 m)⟩
  obtain ⟨f, m, rfl⟩ := h.surj y
  obtain ⟨f, rfl⟩ := (lin n).surjective.comp_left f
  exact ⟨f, (mem f).2 m, rfl⟩

variable {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n}

theorem frame (h : LocalCorrespondence.WD.IsSum U 0 V) (s : Equiv.Perm (Fin n)) :
    V.N = 0 ∧ ∃ X : GL (Fin n) ℂ, ∀ u, V.ρ u = X.1 * diagonal (fun j => (U (s j)).ρ u 0 0) * X⁻¹.1 := by
  obtain ⟨-, j, top, h⟩ := h
  obtain ⟨X, eX⟩ : IsUnit (Matrix.of fun a i => j (s i) a 0) := mulVec_surjective_iff_isUnit.1 <|
    (LinearMap.range_eq_top (f := mulVecLin _)).1 <| top_unique <| top.ge.trans <| iSup_le <| s.surjective.forall.2 fun i _ ⟨y, e⟩ =>
      ⟨Pi.single i (y 0), e ▸ funext fun a => by simp [mulVec, dotProduct, Pi.single_apply]⟩
  refine ⟨X.mul_left_eq_zero.1 ?_, X, fun u => X.eq_mul_inv_iff_mul_eq.2 ?_⟩ <;> ext a i
  · simpa [eX, Matrix.mul_apply, nil_one] using congrFun₂ (h (s i)).1 a 0
  · rw [mul_diagonal]; simpa [eX, Matrix.mul_apply, LocalCorrespondence.LF.nrm] using congrFun₂ ((h (s i)).2 u) a 0

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
include hL

theorem exists_char (U : LocalCorrespondence.WD x 1) : ∃ c : x.Kˣ →* ℂˣ, IsOpen {z | c z = 1} ∧ ∀ u, U.ρ u 0 0 = c (a x u) := by
  obtain ⟨σ, X, -, e⟩ := hL.2.2.surj x 1 U
  obtain ⟨c, -, h⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x 1 σ
  have : Nontrivial σ.V := (RegularReciprocity.WeilDeligneComparison₂.irred_of σ).1
  obtain ⟨y, ne⟩ := exists_ne (0 : σ.V)
  refine ⟨c, ?_, fun u => mul_right_cancel₀ X.det_ne_zero ?_⟩
  · convert (σ.smooth y).preimage (continuous_dk (x := x) (0 : Fin 1)) using 1
    ext z
    have : dk (0 : Fin 1) z = RamanujanSelberg.blockScalarDiagonal 1 z := Units.ext (Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonalSingle_val]; simp [RamanujanSelberg.blockScalarDiagonal])
    simpa [this, h z] using ((smul_left_injective ℂ ne).eq_iff (a := (c z).1) (b := 1)).symm
  · rw [← hL.2.2.cc x 1 σ c h, mul_comm (det _), ← det_mul, ← e, det_mul, det_fin_one (U.ρ u)]

theorem exists_onto {σ} (iso : LocalCorrespondence.WD.Iso (r x n σ) V) (sum : LocalCorrespondence.WD.IsSum U 0 V) :
    ∃ (s : Equiv.Perm (Fin n)) (C : Fin n → x.Kˣ →* ℂˣ) (T : _), Onto C σ T ∧ ∀ k u, (U (s k)).ρ u 0 0 = C k (a x u) := by
  choose C hC eC using fun i => exists_char hL (U i)
  choose t ht using fun i => expo (C i) (hC i)
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin n), Antitone (t ∘ s) := ⟨_, fun i j h => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -t i) h)⟩
  obtain ⟨τ, T, h⟩ := exists_irr (fun i => C (s i)) fun _ => hC _
  obtain ⟨N, X, eX⟩ := frame (hL.2.2.lang x n n _ _ _ τ hs (fun i => ess hL _ (hC _) (ht (s i))) (h.quo fun _ => hC _)) 1
  obtain ⟨N', Y, eY⟩ := frame sum s
  obtain ⟨Z, NZ, eZ⟩ := iso
  have e := fun i u => (det_fin_one _).symm.trans ((hL.2.2.cc x 1 _ _ (chi_cc _ (hC i)) u).trans (eC i u).symm)
  obtain ⟨E, hE⟩ := (hL.2.2.inj x n σ τ).2 ⟨X * Y⁻¹ * Z, by simp [mul_assoc, ← NZ, N, N'], fun u => by
    simp only [Units.val_mul, mul_assoc, ← eZ, eX, eY, Units.inv_mul_cancel_left, e, Equiv.Perm.one_apply]⟩
  exact ⟨s, _, E.symm.toLinearMap ∘ₗ T, ⟨fun y => (h.surj (E y)).imp fun _ k => ⟨k.1, E.symm_apply_eq.2 k.2⟩,
    fun f m g => E.symm_apply_eq.2 ((h.act f m g).trans (by simpa using hE g (E.symm (T f))))⟩, fun _ => eC _⟩

omit hL
variable {I : Set x.K} (h : LevSet I)

def rad : Rad where
  S r := ∃ c ∈ I, r ≤ ‖c‖
  low l := .imp fun _ => .imp_right l.trans
  pos := let ⟨c, m, ne⟩ := h.1; ⟨_, norm_pos_iff.2 ne, c, m, le_rfl⟩
  le := fun ⟨c, m, l⟩ => l.trans (Valued.toNormedField.norm_le_one_iff.2 (h.2 c m))

theorem rad_iff {z : x.K} : (rad h).S ‖z‖ ↔ ∃ c ∈ I, Valued.v z ≤ Valued.v c := exists_congr fun _ => and_congr_right' Valued.toNormedField.norm_le_iff

theorem mem_KL {k} : k ∈ (rad h).grp x.K n ↔ k ∈ PrincipalCongruenceSet₃ n I := Rad.mem_grp.trans <|
  .and (forall₂_congr fun _ _ => Valued.toNormedField.norm_le_one_iff) <|
  .and (forall₂_congr fun _ _ => Valued.toNormedField.norm_le_one_iff) (forall₂_congr fun _ _ => rad_iff h)

end PrincipalCongruenceSubgroup₄
open PrincipalCongruenceSubgroup₄ ArtinGaloisProofs.PrincipalSeriesConstituent

theorem LevUp_holds : ArtinGalois.Fam.F8B_lev.LevUp := fun _ a ε r hL x n σ V U I hI lt iso sum triv => by
  obtain ⟨s, C, T, h, e⟩ := exists_onto hL iso sum
  obtain ⟨φ, m, -, fix, gen⟩ := generator C (I := rad hI) (fun ⟨c, m, l⟩ => l.not_gt (Valued.toNormedField.norm_lt_one_iff.2 (lt c m))) fun z l un k => by
    obtain ⟨u, rfl⟩ := (hL.1 x).1 z
    exact Units.ext ((e k u).symm.trans (triv u _ ((rad_iff hI).1 l) ((zpow_eq_one_iff_right₀ (Nat.cast_nonneg _)
      (Nat.cast_ne_one.2 (mt Ideal.absNorm_eq_one_iff.1 x.v.isPrime.ne_top))).1 (((hL.1 x).2.1 u).symm.trans un))))
  refine ⟨T φ, fun z => ?_, fun k l => by rw [← h.act φ m, fix k ((mem_KL hI).2 l)]⟩
  have : Nontrivial σ.V := (RegularReciprocity.WeilDeligneComparison₂.irred_of σ).1
  obtain ⟨y, ne⟩ := exists_ne (0 : σ.V)
  obtain ⟨f, l, rfl⟩ := h.surj y
  exact ne (gen (_ ⊓ T.ker) inf_le_left (fun g => ⟨R_mem g m, (h.act φ m g).trans (by rw [z, map_zero])⟩) l).2

theorem LevDn_holds : ArtinGalois.Fam.F8B_lev.LevDn := fun _ a ε r hL x n σ V U I hI iso sum ⟨y, ne, fix⟩ u j l d => by
  obtain ⟨s, C, T, h, e⟩ := exists_onto hL iso sum
  obtain ⟨j, rfl⟩ := s.surjective j
  obtain ⟨f, m, ne, fix⟩ : ∃ f ∈ series (psi C), f ≠ 0 ∧ ∀ k ∈ (rad hI).grp x.K n, R k f = f := by
    obtain ⟨f, m, rfl⟩ := h.surj y
    obtain ⟨S, self, orb, fx⟩ := exists_orbit ((rad hI).isCompact x.K n) m
    refine ⟨_, sum_mem fun u l => let ⟨k, _, e⟩ := orb u l; e ▸ R_mem k m, fun z => ?_, fx⟩
    have z := congrArg T z
    rw [map_sum, map_zero, Finset.sum_eq_card_nsmul (b := T f) fun u l => by
      obtain ⟨k, o, rfl⟩ := orb u l; rw [h.act f m, fix k ((mem_KL hI).1 o)], ← Nat.cast_smul_eq_nsmul ℂ] at z
    exact smul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem self)) ne z
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨b, k, hk, rfl⟩ := iwasawa g
  have un := (hL.1 x).2.1 u
  rw [d, zpow_zero] at un; rw [m.2] at ne; rw [← rad_iff hI] at l; rw [e]
  generalize a x u = z at un l
  have val : ∀ z : x.Kˣ, (dk j z).1 = diagonal (Pi.mulSingle j z.1) := fun _ => rfl
  have mem : dk j z ∈ (rad hI).grp x.K n := by
    rw [Rad.mem_grp, ← map_inv, val, val]; simp only [Rad.Mem, ← forall_and]
    intro p q
    obtain ne | rfl := ne_or_eq p q; · simp [ne, Rad.zero]
    obtain ne | rfl := ne_or_eq p j; · simp [ne, Rad.zero]
    simp [un, l]
  have := (m.2 ⟨_, dk_blockTriangular j z⟩ k).symm.trans (by simpa [mul_assoc] using congrFun (fix _ (Rad.conj_mem mem hk)) k : f (dk j z * k) = f k)
  have en : ∀ i, ent i ⟨_, dk_blockTriangular j z⟩ = if i = j then z else 1 := fun i => Units.ext ((diagonalSingle_val j z i).trans (by split_ifs <;> rfl))
  rw [← (mul_eq_right₀ (right_ne_zero_of_mul ne)).1 this]
  exact ((Fintype.prod_eq_single j fun i h => by simp [en, h]).trans (by simp [en, un])).symm

end ArtinSoluble.X.D9
