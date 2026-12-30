import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Voronoi
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
noncomputable section
open Filter Topology Set NumberField
namespace ArtinSoluble.L.Op.FiniteDomination
open Z.K Z.K.Ad
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] {U : Subgroup (GL ι (Af K))}

def hat (a : GL ι (Af K) ⧸ U) : AddSubgroup (ι → Af K) :=
  ⨅ (b : GL ι (Af K)) (_ : ↑b = a), (boxGrp ι univ 1).comap (DistribSMul.toAddMonoidHom _ b⁻¹)

theorem mem_hat {b : GL ι (Af K)} {x} : x ∈ hat (b : _ ⧸ U) ↔ ∀ u ∈ U, u • b⁻¹ • x ∈ box univ 0 1 := by
  simp only [hat, AddSubgroup.mem_iInf, QuotientGroup.eq]
  exact ((Equiv.inv _).trans (.mulRight b)).forall_congr fun c => imp_congr_right fun _ => by
    show c⁻¹ • x ∈ box univ 0 1 ↔ (c⁻¹ * b) • _ ∈ _
    rw [mul_smul, smul_inv_smul]

local instance : ContinuousSMul (GL ι (Af K)) (ι → Af K) := ⟨(Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd⟩

theorem open_box : IsOpen (box univ (0 : ι → Af K) 1) := (Ad.isClopen_box _ _ one_ne_zero).2

theorem int_iff {x : K} : algebraMap K (Af K) x ∈ integralFiniteAdeles₈ K ↔ IsIntegral ℤ x := by
  have e (w : Z.K.Pl K) : val w (algebraMap K (Af K) x) = w.valuation K x := w.valuedAdicCompletion_eq_valuation' x
  refine ⟨fun h => ?_, fun h w => (e w).trans_le (w.valuation_le_one (K := K) ⟨x, h⟩)⟩
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun w => (e w).ge.trans (h w)
  exact y.2

variable (cp : IsCompact (U : Set (GL ι (Af K))))
include cp

theorem hat_open (a : GL ι (Af K) ⧸ U) : IsOpen (hat a : Set (ι → Af K)) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  exact isOpen_iff_eventually.2 fun x hx => (cp.eventually_forall_of_forall_eventually (P := fun x u => u • b⁻¹ • x ∈ box univ 0 1) fun u hu =>
    (open_box.preimage (continuous_snd.smul (continuous_fst.const_smul b⁻¹))).mem_nhds (x := (x, u)) (mem_hat.1 hx u hu)).mono fun _ => mem_hat.2

theorem hat_compact (a : GL ι (Af K) ⧸ U) : IsCompact (hat a : Set (ι → Af K)) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  exact ((Ad.isCompact_box 0 1).image (continuous_const_smul b)).of_isClosed_subset (AddSubgroup.isClosed_of_isOpen _ (hat_open cp _))
    fun x hx => ⟨_, mem_hat.1 hx 1 U.one_mem, by simp⟩

theorem lat_hat (a : GL ι (Af K) ⧸ U) : Lat ((hat a).comap diag).toIntSubmodule where
  lat := isLattice _ (hat_compact cp a) (hat_open cp a)
  smul c v h := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
    refine (mem_hat (x := diag (c • v))).2 fun u hu => ?_
    rw [show diag (c • v) = algebraMap K (Af K) c • diag v from funext fun i => (algebraMap K (Af K)).map_mul c (v i), smul_comm b⁻¹, smul_comm u]
    exact mem_box_one.2 fun i => mul_mem (int_iff.2 c.2) (mem_box_one.1 ((mem_hat (x := diag v)).1 h u hu) i)
  full v := (absorb (isCompact_singleton (x := diag v)) ((hat_open cp a).mem_nhds (hat a).zero_mem)).imp fun m h =>
    ⟨h.1, show diag (m • v) ∈ hat a by rw [map_nsmul]; exact h.2 _ rfl⟩
  den := by
    obtain ⟨m, m0, h⟩ := absorb (hat_compact cp a) (open_box.mem_nhds (mem_box_self _ _))
    exact ⟨m, mod_cast m0, fun v hv i => int_iff.1 (by simpa using mem_box_one.1 (h (diag v) hv) i)⟩

theorem adelic (op : IsOpen (U : Set (GL ι (Af K)))) [MulAction (GL ι K) (GL ι (Af K) ⧸ U)]
    (act : ∀ (γ : GL ι K) (b : GL ι (Af K)), γ • (b : _ ⧸ U) = ↑(γ.map (algebraMap K (Af K)) * b))
    (free : ∀ (γ : GL ι K) (b : GL ι (Af K)), b⁻¹ * γ.map (algebraMap K (Af K)) * b ∈ U → IsOfFinOrder γ → γ = 1) :
    Nonempty (Dominated (GL ι K) (GL ι (Af K) ⧸ U)) := by
  refine of_lattices (fun γ => QuotientGroup.forall_mk.2 fun b e => free γ b ?_) _ (lat_hat cp)
    (fun γ => QuotientGroup.forall_mk.2 fun b v (h : diag v ∈ hat _) => (?_ : diag (γ • v) ∈ hat _)) fun D f => ?_
  · rwa [act, eq_comm, QuotientGroup.eq, ← mul_assoc] at e
  · rwa [act, mem_hat, show diag (γ • v) = γ.map (algebraMap K (Af K)) • diag v from funext ((algebraMap K (Af K)).map_mulVec γ.1 v),
      mul_inv_rev, mul_smul, inv_smul_smul, ← mem_hat]
  have nb := (open_box (K := K) (ι := ι)).mem_nhds (mem_box_self _ _)
  obtain ⟨m, m0, hm⟩ := absorb (f.image diag).isCompact nb
  obtain ⟨n, n0, hn⟩ := absorb (isCompact_iUnion fun i : ι => cp.image (f := (· • (Pi.single i 1 : ι → Af K))) (by fun_prop)) nb
  have col {m : ℕ} (h : m ≠ 0) : ∃ C : Set (Matrix ι ι (Af K)), IsCompact C ∧
      ∀ b : GL ι (Af K), (∀ i, m • b • (Pi.single i 1 : ι → Af K) ∈ box univ 0 1) → b.1 ∈ C := by
    refine ⟨_, (isCompact_integral_finiteAdeles.image (continuous_const_mul (algebraMap K (Af K) (m : K)⁻¹))).matrix, fun b k i j => ⟨_, mem_box_one.1 (k j) i, ?_⟩⟩
    dsimp only
    rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap K (Af K)), ← map_mul, inv_mul_cancel₀ (mod_cast h)]
    simp [Units.smul_def]
  obtain ⟨C, c, hC⟩ := col (mul_ne_zero m0 n0)
  obtain ⟨C', c', hC'⟩ := col one_ne_zero
  have := QuotientGroup.discreteTopology op
  refine ((Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (c'.image MulOpposite.continuous_op))).image
    (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.subset (QuotientGroup.forall_mk.2 fun b h =>
      ⟨b, ⟨hC b fun i => ?_, _, hC' b⁻¹ fun i => ?_, rfl⟩, rfl⟩)
  · rw [mul_smul]
    refine closure_minimal (t := (m • ·) ⁻¹' box univ 0 1) ?_ ((Ad.isCompact_box _ _).isClosed.preimage (continuous_nsmul m))
      (dense_diag.subset_closure_image_preimage_of_isOpen (hat_open cp b) (mem_hat.2 fun u hu => ?_))
    · rintro _ ⟨v, hv, rfl⟩
      exact (Submodule.span_le (p := ((boxGrp ι univ (1 : K)).comap (m • diag)).toIntSubmodule)).2 (fun v hv => hm _ ⟨v, hv, rfl⟩) (h.2 hv)
    · rw [smul_comm b⁻¹, inv_smul_smul, smul_comm u]; exact hn _ (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
  · have := (mem_hat (x := diag (Pi.single i 1))).1 (h.1 i) 1 U.one_mem
    rw [one_smul] at this ⊢
    rwa [show diag (Pi.single i (1 : K)) = Pi.single i 1 from funext fun j => by simp [Pi.single_apply]] at this

end ArtinSoluble.L.Op.FiniteDomination
