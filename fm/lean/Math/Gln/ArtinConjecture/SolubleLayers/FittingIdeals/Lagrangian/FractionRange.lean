import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.EulerFactorUnits
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Exchange
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.HeightOneDescent
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Regularity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences

noncomputable section

namespace ArtinSoluble
variable {A B : Type} [CommRing A] [CommRing B] {e : A →+* B}

theorem Reduction.exists_residue (r : Reduction A B) (x : PrimeSpectrum B) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra B κ) (π : r.O x →+* κ),
      (∀ a, π (algebraMap A _ a) = algebraMap B κ (r.π a)) ∧ (∀ z, IsUnit z ↔ π z ≠ 0) ∧
      RingHom.ker (algebraMap B κ) = x.asIdeal :=
  ⟨x.asIdeal.ResidueField, inferInstance, inferInstance, (IsLocalRing.residue _).comp (r.red x),
    fun a => congrArg (IsLocalRing.residue _) (r.red_algebraMap x a),
    fun _ => (isUnit_map_iff _ _).symm.trans isUnit_iff_ne_zero, Ideal.ker_algebraMap_residueField _⟩

theorem Charts.range_le_fracRange : e.range ≤ fracRange e := fun _ ⟨a, h⟩ => ⟨1, one_mem _, a, by simp [h]⟩

theorem Charts.mem_fracRange_of_mul [IsDomain A] [IsDomain B] (he : Function.Injective e) {d z : B}
    (hd : d ∈ fracRange e) (h0 : d ≠ 0) (h : d * z ∈ fracRange e) : z ∈ fracRange e := by
  obtain ⟨s, hs, a, ha⟩ := hd
  obtain ⟨t, ht, b, hb⟩ := h
  refine ⟨t * a, mul_mem ht (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (f := e) ?_)), s * b, ?_⟩
  · exact ha ▸ mul_ne_zero ((map_ne_zero_iff e he).2 (nonZeroDivisors.ne_zero hs)) h0
  · simp only [map_mul, ← ha, ← hb]; ring

end ArtinSoluble

namespace ArtinSoluble.R.Slice.Graphs
open Iwasawa Charts Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {L : D.Layer}
  {Q I : Finset D.Probe} {y : D.Pt X.toSliceRing} [X.Principal] (C : X.Graphs)

def GK : Matrix D.Probe D.Probe C.𝔬 := .of fun a b => ∑ g, C.M.G false ⊤ (a, 1) (b, g)

def DK (x : PrimeSpectrum (Iwasawa X.Λbar (D.T C.S₀))) (I : Finset D.Probe) : X.O x :=
  (X.sys false false).kurihara C.S₀ (fun q : I => q.1.toMarked) (X.twistO le_rfl subset_rfl x) Finset.univ

theorem GK_skew_symm (hQ : (⊤ : D.Layer).Splits Q) (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) : C.GK b a = -C.GK a b := by
  refine (Finset.sum_congr rfl fun g _ => ?_).trans (Finset.sum_neg_distrib _)
  rw [← C.M.G2_inv false ⊤ Q Layer.safe_top hQ b hb a ha g⁻¹]
  simpa [Layer.isAnticyclotomic_top.cGal_eq] using C.M.G2_skew false ⊤ Q Layer.safe_top hQ (⟨a, ha⟩, 1) (⟨b, hb⟩, g)

theorem isKurihara_summedMatrixK_minors (hQ : (⊤ : D.Layer).Splits Q) :
    (X.sys false false).IsKurihara C.S₀ (fun q : Q => q.1.toMarked) (X.twistO le_rfl subset_rfl ⊥) fun J =>
      X.twistO le_rfl subset_rfl ⊥ (X.Θ false false C.S₀) * pminor (C.GK.submatrix Subtype.val Subtype.val) J := by
  have : IsFiniteZpModule p (Cl D.K.toSubgroup C.S₀) := System.zpFinite C.large.toIsLevel
  have h := C.M.G6 false false ⊤ Q Layer.safe_top Layer.isAnticyclotomic_top.abelian hQ C.S₀ subset_rfl C.large.toIsLevel
    (by simp) C.𝔬 (.id _) 1 0 0 (by simp) (by simp) 1 ⊤ (fun _ _ => rfl) (by simp)
  have e : twistAt (D.toTorus le_rfl subset_rfl) ((RingHom.id C.𝔬).comp (algebraMap (Iwasawa X.Λ (D.T C.S₀)) _))
      1 ⊤ (fun _ _ => rfl) = X.twistO le_rfl subset_rfl ⊥ :=
    RingHom.ext fun r => map_twistAt_of_trivial _ _ _ _ _ (RingHom.id C.𝔬) (fun _ => rfl) r
  rw [e] at h
  convert h using 4
  ext a b
  simp [GK, Layer.block, Layer.branchGal]

variable {x : PrimeSpectrum (Iwasawa X.Λbar (D.T C.S₀))}

theorem through_K_of_le (t b : Bool) (h : X.SafeAt ⊤ Q y) (hx : x ≤ X.inflate C.toΓ y) :
    (X.sys t b).Through C.S₀ (fun q : Q => q.1.toMarked) (X.twistO le_rfl subset_rfl x) := by
  rw [← spec_comp_twistO _ _ hx]; exact (C.through_K t b h).map _

theorem DK_eq_kurihara (h : X.SafeAt ⊤ Q y) (hx : x ≤ X.inflate C.toΓ y) (hI : I ⊆ Q) : C.DK x I =
    (X.sys false false).kurihara C.S₀ (fun q : Q => q.1.toMarked) (X.twistO le_rfl subset_rfl x) (I.subtype _) := by
  refine ((C.through_K_of_le false false h hx).kurihara_comp (κ := I) (Subtype.impEmbedding _ _ hI)
    Finset.univ).trans (congrArg _ ?_)
  ext a
  simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨b, rfl⟩; exact b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩

theorem specialise_kuriharaNumber_eq_theta_mul_minor (h : X.SafeAt ⊤ Q y) (hx : x ≤ X.inflate C.toΓ y) (hI : I ⊆ Q) :
    ((X.reduction (D.T C.S₀)).spec bot_le).toRingHom (C.DK x I) =
      X.twistO le_rfl subset_rfl ⊥ (X.Θ false false C.S₀) * pminor C.GK I := by
  rw [C.DK_eq_kurihara h hx hI, ← (C.through_K_of_le _ _ h hx).kurihara_map, spec_comp_twistO,
    (C.through_K_of_le _ _ h bot_le).eq (C.isKurihara_summedMatrixK_minors h.splits)]
  refine congrArg (_ * ·) ((principalMinor_submatrix C.GK (Function.Embedding.subtype _) _).trans ?_)
  rw [Finset.subtype_map_of_mem hI]

theorem exchange (hy : D.MemOpenSet y) (hx : x ≤ X.inflate C.toΓ y) (h1 : x.asIdeal.height ≤ 1) :
    Exchange (X.SafeAt ⊤ · y) fun I => IsUnit (C.DK x I) := by
  obtain ⟨κ, _, _, π, hπ, hu, hk⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra (Iwasawa X.Λbar (D.T C.S₀)) κ)
      (π : X.O x →+* κ), (∀ a, π (algebraMap _ _ a) = algebraMap _ κ ((X.reduction (D.T C.S₀)).π a)) ∧
      (∀ z, IsUnit z ↔ π z ≠ 0) ∧ RingHom.ker (algebraMap _ κ) = x.asIdeal :=
    (X.reduction (D.T C.S₀)).exists_residue x
  let γ : Cl D.K.toSubgroup C.S₀ →ₜ* D.T C.S₀ := D.toTorus le_rfl subset_rfl
  have := KuriharaSlice.isLocalHom_push (X := X) C.large.toIsLevel γ
  have hV : (X.V.twist (D.branch _ false)).twistBy (D.toT C.S₀) = D.Vtw X.toSliceRing (D.toT C.S₀) := by
    rw [X.twistBy_eq_Vtw]; ext1 g; simp
  have hW : ((D.univ X.V false C.S₀).map (push X.Λbar γ).toRingHom).base κ =
      (D.Vtw X.toSliceRing (D.toT C.S₀)).base κ := by
    rw [KuriharaSlice.univ_map_push X false γ (D.toT C.S₀) fun g => D.toTorus_toCl _ _ g, hV]
  have hf (r) : π (X.twistO le_rfl subset_rfl x r) =
      algebraMap _ κ ((push X.Λbar γ).toRingHom (mapCoeff _ (Ideal.Quotient.mk X.𝔓) r)) :=
    (hπ (push X.Λ γ r)).trans (congrArg (algebraMap _ κ) (push_mapCoeff γ _ r).symm)
  have hl (Q) (h : X.SafeAt ⊤ Q y) := C.laws.lined_of_through C.large.toIsModulus π _ hf hW
    (Q := fun q : Q => q.1) (C.through_K_of_le false false h hx) fun q => by
      have : D.toTorus le_rfl subset_rfl (cl D.K C.S₀ q.1.φ) = 1 := (D.toTorus_cl _ _ q.1.φK.2).trans
        (q.1.toT_eq_one_of_mem_decomposition (q.1.notMem C.large.toIsGoodModulus) q.1.isDeep.isFrob.mem_D)
      simp [this]
  have : CA.IsCNL (Iwasawa X.Λbar (D.T C.S₀)) := {}
  refine LagrangianExchange.exchange hy ?_ (fun v hv => ?_) hl fun Q h I hI => ?_
  · exact near_map C.large.toIsPrimeSet _ (fun g hg => by rw [← Tor.ofCl_toCl, hg, map_one]) C.toΓ
      (Tor.map_toTor _) _ fun a ha => LagrangianExchange.push_mem _ _ hx (hk ▸ ha)
  · refine C.large.regular C.cStable (D.toT C.S₀) (.id _) (fun _ => rfl) (algebraMap (Iwasawa X.Λbar _) κ)
      (hk ▸ h1) _ (fun g => ⟨X.V.twist (D.branch _ false) g, ?_⟩) _ hv
    rw [← hV]
    ext i j
    exact (congrArg (algebraMap _ κ) (MatRep.twistBy_apply _ _ g i j)).trans (map_mul ..)
  · obtain ⟨u, H⟩ := C.laws.kurihara_truth C.large.toIsModulus π _ hf hW
      (C.through_K_of_le false false h hx) (hl Q h)
    rw [hu, C.DK_eq_kurihara h hx hI, H, Ne, Units.mul_right_eq_zero]

theorem theta_mul_summedMatrixK_mem_range (h : X.SafeAt ⊤ Q y) {a b} (ha : a ∈ Q) (hb : b ∈ Q) :
    X.twistO le_rfl subset_rfl ⊥ (X.Θ false false C.S₀) * C.GK a b ∈ (C.incl y).range := by
  have h2 (x : PrimeSpectrum (Iwasawa X.Λbar (D.T C.S₀))) : IsUnit (2 : X.O x) := by
    rw [← map_ofNat (algebraMap (Iwasawa X.Λ (D.T C.S₀)) (X.O x)) 2]
    refine Reduction.isUnit_algebraMap _ _ (Ideal.notMem_of_isUnit _ ?_)
    rw [map_ofNat]
    exact (CharP.isUnit_ofNat_iff (p := p) Fact.out).2 fun h =>
      D.p_ne_two ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
  refine (X.reduction (D.T C.S₀)).mem_sub_of_height_one _ fun x hx h1 => ?_
  have h0 := C.specialise_kuriharaNumber_eq_theta_mul_minor h hx (Finset.empty_subset _)
  rw [pminor_empty, mul_one] at h0
  rw [← h0]
  exact mul_entry_mem_range (ok := (X.SafeAt ⊤ · y)) (h2 ⊥).ne_zero (fun Q hQ => C.GK_skew_symm hQ.splits)
    (fun Q hQ I hI => by rw [h0, C.specialise_kuriharaNumber_eq_theta_mul_minor hQ hx hI]) (C.exchange h.inU hx h1.le) (Reduction.spec_injective _ _)
    (fun z d => Reduction.mem_sub_of_sq _ x (h2 x)) h ha hb

theorem mem_fracRange (t : Bool) (h : X.SafeAt L Q y) (z w) : C.G t L Q z w ∈ fracRange (C.incl y) := by
  obtain ⟨Q', -, h1, h2, H⟩ := C.M.G7 L Q h.safe h.splits _ z.1.2
  have ok : X.SafeAt ⊤ Q' y := ⟨Layer.safe_top, h1.mono le_top, h.inU, fun q hq =>
    (em (q ∈ Q)).elim (h.simple q) fun k => C.laws.simple_of_sameRoots (h2 q hq k) (h.simple _ z.1.2)⟩
  have hr (a : Iwasawa X.Λ (D.T C.S₀)) : algebraMap _ C.𝔬 a ∈ fracRange (C.incl y) :=
    range_le_fracRange ⟨_, AlgHom.commutes _ a⟩
  have hθ : X.twistO le_rfl subset_rfl ⊥ (X.Θ false false C.S₀) ≠ 0 := by
    have : D.toTorus le_rfl subset_rfl = D.classGroupToMinusQuotient C.S₀ := by
      ext g; obtain ⟨g, rfl⟩ := toCl_surjective _ _ g; exact D.toTorus_toCl _ _ g
    rw [twistO, this]; exact (C.M.regular false false).ne_zero
  obtain ⟨d, h3, h4, h5⟩ := H _ hr (fun a b => by
    simpa only [Layer.block, GK, Matrix.of_apply, Pi.one_apply, mul_one] using
      mem_fracRange_of_mul (C.incl_injective y) (hr _) hθ (range_le_fracRange (C.theta_mul_summedMatrixK_mem_range ok a.2 b.2))) t z w
  exact mem_fracRange_of_mul (C.incl_injective y) h3 h4 h5

end ArtinSoluble.R.Slice.Graphs
