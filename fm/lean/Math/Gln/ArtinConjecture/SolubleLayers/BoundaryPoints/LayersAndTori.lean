import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Twist
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tori
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Jet
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Tori
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}

namespace Fields.TotallyRealLayer
variable (L)
theorem isConj : IsConj L.K D.g₀ := by
  have f : D.g₀ ∈ L.F.toSubgroup := D.Ω_le _ L.reach D.g₀_mem
  have c := LayerAuxiliary.isConj D
  exact ⟨fun x => and_congr (c.conj x) (Place.Aux.conj_iff f x), fun h => c.not_mem h.1, ⟨c.sq, L.F.mul_mem f f⟩, c.eps⟩
theorem mem_of_Ω {g : 𝔾 p} (h : g ∈ D.K) (k : g ∈ D.Ω) : g ∈ L.K ∧ eps p g = 1 := by
  refine ⟨LayerAuxiliary.mem_K L h k, Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)⟩
  obtain ⟨M, -, e, -⟩ := LayerAuxiliary.exists_cyc L m
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact ((e g).1 (LayerAuxiliary.mem_K M h k)).2

theorem exists_cyc (m : ℕ) : ∃ L', L.Abelian L' ∧ (∀ g, g ∈ L'.K ↔ g ∈ L.K ∧ (p : ℤ_[p]) ^ m ∣ eps p g - 1) ∧
    UnramOutside L.K L'.K (pPlaces p) ∧
    ∃ γ : L.G, ∏ᶠ η ∈ L.chars L' \ {1}, (1 - (η γ : Qp p) ^ 2) = (L'.K.toSubgroup.relIndex L.K : Qp p) := 
  LayerAuxiliary.exists_cyc L m
variable {L}
theorem Abelian.finite (h : L.Abelian L') : (L.chars L').Finite := LayerAuxiliary.finite h
theorem Abelian.ncard (h : L.Abelian L') : (L.chars L').ncard = L'.K.toSubgroup.relIndex L.K := LayerAuxiliary.ncard h
theorem Abelian.isReal (h : L.Abelian L') {η} (hη : η ∈ L.chars L') : L.IsReal η := 
  ⟨Subgroup.isOpen_mono (H₁ := L'.K.toSubgroup.subgroupOf L.K) hη (L'.K.isOpen.preimage continuous_subtype_val),
    (LayerAuxiliary.pow_mem L').2.imp fun n e g => (map_pow η g _).symm.trans
      (hη _ ⟨D.K.pow_mem g.2.1 _, e g (D.K_le_F g.2.1)⟩), fun g k => hη g (LayerAuxiliary.mem_K L' g.2.1 k)⟩
theorem isReal_one : L.IsReal 1 := ⟨by simp, ⟨0, by simp⟩, by simp⟩
@[simp] theorem ram_one : L.ram 1 = ∅ := by simp [ram]
theorem IsReal.ram {η} (h : L.IsReal η) : IsPrimeSet L.K (L.ram η) ∧ ∀ w ∈ L.ram η, w.IsFixed := by
  obtain ⟨M, hM⟩ := LayerAuxiliary.exists_field _ h.isOpen
  obtain ⟨S, s1, s2⟩ := M.exists_level
  exact ⟨⟨fun γ k w ⟨g, a, b⟩ => ⟨⟨γ, k⟩ * g * ⟨γ, k⟩⁻¹, Place.conj_mem_I_smul.2 a, by simpa using b⟩,
    s1.finite.subset (Set.image_mono fun w ⟨g, a, b⟩ => by_contra fun n => b ((hM g).1 (s2 w n a)))⟩,
    fun w ⟨g, a, b⟩ => by_contra fun n => b (h.triv g (D.Ω_fixed _ (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia n a)))⟩
end Fields.TotallyRealLayer

theorem Fam.N_mem (Y : Fam D) : (Y.N : Set (𝔾 p)) ∈ nd 1 := LayerAuxiliary.N_mem Y

structure Data.Above (Y : Data D) (L L' : D.TotallyRealLayer) (B B' : Finset (Marked p)) : Prop where
  isTestPrimeSet₂ : Y.Probes L' B'
  eq : ∀ T, lev L'.K T B' = lev L.K T B
  card : B'.card = L'.K.toSubgroup.relIndex L.K * B.card

theorem Data.Probes.mono (h : Y.Probes L B) (k : J ⊆ B) : Y.Probes L J := ⟨fun q a => h.1 q (k a), h.2.mono k⟩
theorem Data.Probes.exists_above (hB : Y.Probes L B) (h : L.Abelian L') : ∃ B', Y.Above L L' B B' := by
  obtain ⟨Δ, _, _, π, o, k, c⟩ := LayerAuxiliary.exists_gal h
  choose s hs using o
  choose z z1 z2 using fun i : Δ × B => LayerAuxiliary.exists_isProbe_smul (hB.1 i.2 i.2.2) (s i.1).2.1
  have inj : ∀ i j, ∀ g ∈ L'.K, g • (z i).w = (z j).w → i = j := by
    rintro ⟨i, a⟩ ⟨j, b⟩ g hg e
    let x : L.G := (s j)⁻¹ * (⟨g, L.K_mono h.1 hg⟩ * s i)
    rw [z2, z2, ← inv_smul_eq_iff, ← mul_smul g, ← mul_smul] at e
    obtain rfl : a = b := Subtype.ext (hB.2 a a.2 b b.2 x x.2 e)
    have := (k x).2 (LayerAuxiliary.split_of_isProbe L' (hB.1 a a.2) ⟨Place.mem_D.2 e, x.2.1⟩)
    simp only [x, map_mul, map_inv, hs, (k ⟨g, L.K_mono h.1 hg⟩).2 hg, one_mul, inv_mul_eq_one] at this
    rw [this]
  refine ⟨Finset.univ.image z, ⟨Finset.forall_mem_image.2 fun i _ => z1 i, Finset.forall_mem_image.2 fun i _ =>
    Finset.forall_mem_image.2 fun j _ g hg e => congrArg z (inj i j g hg e)⟩, fun T => congrArg (T ∪ ·) ?_, ?_⟩
  · refine subset_antisymm (Set.iUnion₂_subset (Finset.forall_mem_image.2 ?_)) (Set.iUnion₂_subset ?_)
    · rintro i - _ ⟨g, hg, rfl⟩
      exact Set.mem_iUnion₂.2 ⟨_, i.2.2, g * s i.1, mul_mem (L.K_mono h.1 hg) (s i.1).2, by rw [z2, mul_smul]⟩
    · rintro a ha _ ⟨g, hg, rfl⟩
      exact Set.mem_iUnion₂.2 ⟨z (π ⟨g, hg⟩, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), _,
        (k (⟨g, hg⟩ * (s (π ⟨g, hg⟩))⁻¹)).1 (by simp [hs]), by simp [z2, mul_smul]⟩
  · rw [Finset.card_image_of_injective _ fun i j e => inj i j 1 (one_mem _) (by rw [e, one_smul]), ← c]; simp
theorem Data.Above.insert (a : Y.Above L L' B B') (h : L.Abelian L') (hq : Y.Probes L (insert q B)) (n : q ∉ B) :
    Y.Probes L' (insert q B') ∧ q ∉ B' := by
  have k : ∀ b ∈ B', ∀ g ∈ L'.K, g • b.w ≠ q.w := fun b hb g hg e => by
    obtain ⟨c, hc, γ, hγ, e⟩ := Set.mem_iUnion₂.1 (((a.eq ∅).le (.inr (Set.mem_iUnion₂.2 ⟨b, hb, g, hg, e⟩))).resolve_left id)
    exact n (hq.2 c (by simp [hc]) q (by simp) γ hγ e ▸ hc)
  refine ⟨⟨(Finset.forall_mem_insert ..).2 ⟨hq.1 q (by simp), a.isTestPrimeSet₂.1⟩, ?_⟩, fun m => k q m 1 (one_mem _) (one_smul ..)⟩
  simp only [Distinct, Finset.forall_mem_insert, implies_true, true_and]
  exact ⟨fun b hb g hg e => (k b hb _ (inv_mem hg) (inv_smul_eq_iff.2 e.symm)).elim,
    fun b hb => ⟨fun g hg e => (k b hb g hg e).elim, a.isTestPrimeSet₂.2 b hb⟩⟩

instance LayerAuxiliary.N_normal : (Y.N.subgroupOf L.K).Normal := ⟨fun _ n g => LayerAuxiliary.N_conj g.2.1 n⟩

theorem LayerAuxiliary.H_θ (h) (m : h ∈ Y.N.subgroupOf L.K ⊓ commutator L.G) : L.isConj.θ h ∈ Y.N.subgroupOf L.K ⊓ commutator L.G :=
  ⟨LayerAuxiliary.N_θ m.1, (Abelianization.ker_of L.G).le (Abelianization.commutator_subset_ker (Abelianization.of.comp L.isConj.θ) m.2)⟩

namespace Torus
variable (𝒯 : Torus Y L) {R : Type} [CommRing R] [Algebra ℤ_[p] R]

def frame : Frame L.G where
  H := Y.N.subgroupOf L.K ⊓ commutator L.G
  normal := inferInstance
  θ := L.isConj.θ
  σ := 𝒯.σ
  θ_mem := LayerAuxiliary.H_θ
  θ_surj := fun h m => ⟨_, LayerAuxiliary.H_θ _ (Subgroup.Normal.conj_mem' inferInstance h m L.isConj.φ),
    Subtype.ext (by simp only [IsConj.coe_θ, Subgroup.coe_mul, Subgroup.coe_inv, IsConj.coe_φ]; group)⟩
  central := fun g => ⟨Subgroup.commutator_le_left (Y.N.subgroupOf L.K) ⊤
      (Subgroup.commutator_mem_commutator (g₁ := 𝒯.σ) 𝒯.σ_mem (Subgroup.mem_top g)),
    Subgroup.commutator_mem_commutator (Subgroup.mem_top 𝒯.σ) (Subgroup.mem_top g)⟩

theorem anti_l (i) : L.isConj.Anti (𝒯.l i) := fun x => (𝒯.coord i).anti x _ rfl

theorem testPrime_mem_lines (h : Y.IsTestPrime q) : q ∈ 𝒯.Lines := by
  have s := LayerAuxiliary.isStd_of_isProbe L h
  obtain ⟨y, r, f, e⟩ := h.frob
  have m := LayerAuxiliary.regular_mem L r
  refine ⟨s, fun k => (LayerAuxiliary.isConj D).not_mem ?_,
    fun i => (𝒯.anti_l i).sq (𝒯.coord i).hom m (by rwa [inK_of_mem s.isFrob.1]), ?_⟩
  · simpa using D.K.mul_mem (D.K.inv_mem m.1) (𝒯.modulus.split _ k ⟨Place.Aux.frob_mem f, D.Ω_galois.le (LayerAuxiliary.regular_Ω r)⟩)
  · obtain ⟨γ, k, x, n, rfl⟩ := r
    exact ⟨γ, k, _, mul_mem n (LayerAuxiliary.N_θ n), by simp [e, mul_assoc]⟩
theorem line_good (h : q ∈ 𝒯.Lines) : ∀ w ∈ q.w.prime L.K, D.Good w := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨s, -, -, γ, k, x, n, e⟩ := h
  refine (D.good_smul (D.K_le_F hg.1)).2 ⟨s.moving.not_mem_pPlaces, _, s.isFrob.mem_D, ?_⟩
  rw [e, D.goodElt_conj (D.K_le_F k)]
  refine ⟨mul_mem (LayerAuxiliary.N_K n) D.g₀_good.1, (map_mul D.toΓ ⟨x, LayerAuxiliary.N_K n⟩ ⟨_, D.g₀_good.1⟩).trans_ne ?_⟩
  rw [LayerAuxiliary.toΓ_eq_one (g := ⟨x, LayerAuxiliary.N_K n⟩) n.1, one_mul]
  exact D.g₀_good.2
theorem new (h : Y.Probes L J) : New L.K 𝒯.S J := ⟨fun q a => (𝒯.testPrime_mem_lines (h.1 q a)).1, fun q a => (𝒯.testPrime_mem_lines (h.1 q a)).2.1, h.2⟩
theorem frequently_isProbe_near {x : L.G} (h : x ∈ 𝒯.frame.H) : ∃ᶠ q in near L.K (x * 𝒯.frame.θ x * L.isConj.φ : L.G), Y.IsTestPrime q := by
  have n : ↑x ∈ Y.N := h.1
  have c := (LayerAuxiliary.isConj D).mul x.2.1 (LayerAuxiliary.eps_eq_one_of_toGQ_eq_one n.1)
  rw [show ((x * 𝒯.frame.θ x * L.isConj.φ : L.G) : 𝔾 p) = x * D.g₀ * (x * D.g₀) by simp [frame, mul_assoc]]
  refine frequently_inf_principal.2 ((frequently_inf_principal.1
    (frequently_inert c.not_mem c.sq c.eps (LayerAuxiliary.eventually_N Y.toFam _))).mono fun q ⟨s, y, m, e⟩ => ?_)
  have : Y.IsTestPrime q := ⟨s, y, ⟨1, one_mem _, _, Y.N.mul_mem m n, by group⟩, e⟩
  exact ⟨LayerAuxiliary.isStd_of_isProbe L this, this⟩

theorem exists_aux {P} (hP : Thick L.K P) {T} (hT : IsPrimeSet L.K T) : ∃ Q, AuxSet L.K D.g₀ P T Q ∧ L.IsModulus (𝒯.S ∪ Q) ∧
    ∀ w ∈ Q, ∃ i, 𝒯.l i ∈ Tame L.K 𝒯.S ∧ ∃ g : L.G, ↑g ∈ w.D ∧ 𝒯.l i g ≠ 0 := by
  obtain ⟨i, t, n⟩ := 𝒯.star
  have a := Thick.ne_zero t.1 𝒯.modulus.level.1 (LayerAuxiliary.eps_eq_one_of_toGQ_eq_one 𝒯.σ_mem.1) n
  have b := Thick.hom (K := L.K) (D.toΓ.toMonoidHom.comp (Subgroup.inclusion L.le))
    (D.toΓ.continuous.comp (continuous_inclusion L.le)) (isLevel_pPlaces _).1 (fun x ⟨w, u, v⟩ => toTor_inertia u v)
    (σ := L.isConj.φ) (by simp [D.eps_g₀]) D.g₀_good.2
  obtain ⟨Q, h⟩ := exists_auxSet D.p_ne_two (D.K_complex.mono L.le) L.isConj (hP.and (a.and b)) hT
  choose φ hφ using Place.exists_isFrob L.K
  have f := fun w k => (h.frob w k ⟨φ w, (hφ w).1⟩ (hφ w)).2
  have m := 𝒯.modulus
  exact ⟨Q, h.anti subset_rfl fun _ => And.left, ⟨m.level.union h.primeSet, fun _ k => .inl (m.R_subset k),
    fun w k => k.1.elim (fun s => m.good w ⟨s, k.2⟩) fun s => ⟨⟨k.2, _, (hφ w).mem_D, (hφ w).1.1, (f w s).2⟩, h.deep w s⟩,
    fun w k => k.imp (m.conj w) (h.conj w).2, fun w k => k.elim (m.split w) fun s _ x => (h.degree w s x.1).1⟩,
    fun w k => ⟨i, t, ⟨φ w, (hφ w).1⟩, (hφ w).mem_D, (f w k).1⟩⟩

theorem _root_.ArtinSoluble.D.LayerAuxiliary.homs_res (h : L'.F ≤ L.F) {l S} (a : l ∈ Homs L.K S) :
    l ∘ Subgroup.inclusion (L.K_mono h) ∈ Homs L'.K S :=
  ⟨fun x y => a.1 (Subgroup.inclusion (L.K_mono h) x) (Subgroup.inclusion (L.K_mono h) y),
    a.2.1.comp (continuous_inclusion (L.K_mono h)), fun w n g k => a.2.2 w n _ k⟩

theorem _root_.ArtinSoluble.D.LayerAuxiliary.tame_res (h : L'.F ≤ L.F) {l S} (a : l ∈ Tame L.K S) :
    l ∘ Subgroup.inclusion (L.K_mono h) ∈ Tame L'.K S := ⟨LayerAuxiliary.homs_res h a.1, fun w n g k => a.2 w n _ k⟩

def res (h : L'.F ≤ L.F) : Torus Y L' where
  S := 𝒯.S
  k := 𝒯.k
  l i := 𝒯.l i ∘ Subgroup.inclusion (L.K_mono h)
  ell := 𝒯.ell
  ξ₀ := 𝒯.ξ₀
  σ := ⟨𝒯.σ, (L'.mem_of_Ω 𝒯.σ.2.1 (D.Ω_fixed _ 𝒯.σ_mem.1)).1⟩
  σ_mem := 𝒯.σ_mem
  modulus := { 𝒯.modulus with
    level := 𝒯.modulus.level.mono (L.K_mono h)
    good := fun w k => (𝒯.modulus.good w k).imp_right (·.mono (L.K_mono h)) }
  coord := fun i => ⟨LayerAuxiliary.homs_res h (𝒯.coord i).hom, fun _ _ e => (𝒯.coord i).anti _ _ e,
    fun γ k w m _ _ a e => (𝒯.coord i).inv γ ⟨h k.1, k.2⟩ w m _ _ a e⟩
  ell_eq := fun w m g k => 𝒯.ell_eq w m (Subgroup.inclusion (L.K_mono h) g) k
  star := 𝒯.star.imp fun _ a => ⟨LayerAuxiliary.tame_res h a.1, a.2⟩
  ξ₀_eq := fun g => 𝒯.ξ₀_eq (Subgroup.inclusion (L.K_mono h) g)
  deep := fun w k => (𝒯.deep w k).imp fun i ⟨t, g, a, b⟩ => (LayerAuxiliary.pow_mem L').2.elim fun n e =>
    ⟨LayerAuxiliary.tame_res h t, ⟨g.1 ^ p ^ n, D.K.pow_mem g.2.1 _, e g (D.K_le_F g.2.1)⟩, pow_mem a _,
      (Homs.pow t.1 g (p ^ n)).trans_ne (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne _)) b)⟩

theorem exists_full (h : L.Abelian L') : ∃ 𝒯', 𝒯.TorusEnlargement 𝒯' ∧ (𝒯'.res h.1).Full := by
  obtain ⟨i, t, n⟩ := 𝒯.star
  obtain ⟨Q, a, m', -⟩ := (𝒯.res h.1).exists_aux (Thick.ne_zero (LayerAuxiliary.homs_res h.1 t.1) (𝒯.res h.1).modulus.level.1
    (σ := (𝒯.res h.1).σ) (LayerAuxiliary.eps_eq_one_of_toGQ_eq_one 𝒯.σ_mem.1) n) (isPrimeSet_empty _)
  have m := 𝒯.modulus
  obtain ⟨𝒯', e, s⟩ := 𝒯.exists_addPrimes (Q := primesOf L.K Q) (by
    refine ⟨m.level.union (isPrimeSet_primesOf _ a.primeSet.finite), fun _ k => .inl (m.R_subset k), ?_, ?_, ?_⟩
    · rintro w ⟨k | ⟨w, k, g, hg, rfl⟩, n⟩
      · exact m.good w ⟨k, n⟩
      · exact ⟨(D.good_smul (D.K_le_F hg.1)).2 (m'.good w ⟨.inr k, by simpa using n⟩).1,
          Place.IsDeep.smul ⟨(a.deep w k).1, fun x d => (a.deep w k).2 ⟨d.1, a.degree w k d.1⟩⟩ hg⟩
    · rintro w (k | ⟨w, k, g, hg, rfl⟩)
      · exact .inl (m.conj w k)
      · exact .inr ⟨_, (a.conj w).2 k, _, (L.isConj.conj g).2 hg, by simp [mul_smul]⟩
    · rintro w (k | ⟨w, k, g, hg, rfl⟩)
      · exact m.split w k
      · exact fun x d => (Place.Aux.conj_iff (D.K.inv_mem hg.1) x).1 (by
          rw [inv_inv]; exact (a.degree w k (Place.mem_D_smul.1 d.1)).1)) (by
    rintro _ ⟨w, k, g, hg, rfl⟩
    obtain ⟨φ, f⟩ := w.exists_isFrob L'.K
    exact ⟨i, t, ⟨g, hg⟩ * ⟨φ, L.K_mono h.1 f.1⟩ * ⟨g, hg⟩⁻¹, Place.conj_mem_D_smul.2 f.mem_D,
      (Homs.conj t.1 _ _).trans_ne (a.frob w k ⟨φ, f.1⟩ f)⟩)
  obtain ⟨x, -, hx⟩ := a.exists_isDual D.p_ne_two L'.isConj
  exact ⟨𝒯', e, fun J hJ => ⟨x, (hx J fun q k => ⟨(LayerAuxiliary.isStd_of_isProbe L' (hJ.1 q k)).toIsDeep,
    LayerAuxiliary.exists_sq_eq_of_isProbe L' (hJ.1 q k)⟩).mono subset_rfl fun w k => s.ge (.inr ⟨w, k, 1, one_mem _, one_smul ..⟩)⟩⟩

theorem exists_spans : ∃ 𝒯₁ 𝒯₂ : Torus Y L, 𝒯.TorusEnlargement 𝒯₁ ∧ 𝒯₂.S = 𝒯₁.S ∧ 𝒯₂.σ = 𝒯₁.σ ∧ 𝒯₂.Spans ∧ ∀ ξ, ∃ ξ', 𝒯₂.twist ξ' = 𝒯₁.twist ξ := by
  obtain ⟨Q, a, m, d⟩ := 𝒯.exists_aux Thick.top (isPrimeSet_empty _)
  obtain ⟨𝒯₁, e, s⟩ := 𝒯.exists_addPrimes m d
  obtain ⟨𝒯₂, h⟩ := TorAux.exists_spans L.isConj 𝒯₁ a (s ▸ Set.subset_union_right)
  exact ⟨𝒯₁, 𝒯₂, e, h⟩

variable (Y L) in
theorem exists_torus : ∃ 𝒯 : Torus Y L, 𝒯.Full ∧ 𝒯.Spans := by
  obtain ⟨𝒯₀⟩ := TorAux.nonempty_torus Y D.low.isConj
  have ab : L.Abelian L := ⟨le_rfl, fun _ a _ b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)⟩
  obtain ⟨𝒯, -, f⟩ := (𝒯₀.res (L' := L) (LayerAuxiliary.pow_mem L).1).exists_full ab
  obtain ⟨𝒯₁, 𝒯₂, e, s, -, h, -⟩ := 𝒯.exists_spans
  exact ⟨𝒯₂, f.mono (e.le.S.trans s.ge), h⟩

structure IsTwist (χ η : L.G →* Rˣ) : Prop where
  conj : ∀ g, (χ g * χ (L.isConj.θ g) : R) = algebraMap ℤ_[p] R (eps p g) * η g ^ 2
  real : ∀ g : L.G, ↑g ∈ D.Ω → η g = 1
  triv : ∀ g : L.G, ↑g ∈ D.Ω → (∀ i, 𝒯.l i g = 0) → χ g = 1

theorem isTwist (ξ) {η} (h : L.IsReal η) : 𝒯.IsTwist (𝒯.twist ξ * η) η := by
  refine ⟨fun g => ?_, h.triv, fun g k z => ?_⟩
  · have a : η (L.isConj.θ g) = η g := mul_inv_eq_one.1 ((map_mul_inv η _ _).symm.trans (h.triv _ (by
      simpa [mul_assoc] using mul_mem D.g₀_mem (D.Ω_galois.conj_mem g (D.K_le_F g.2.1) _ (inv_mem D.g₀_mem)))))
    have b : 𝒯.π (L.isConj.θ g) = (𝒯.π g)⁻¹ := congrArg Multiplicative.ofAdd (funext fun i => 𝒯.anti_l i g)
    have c : L.half zq (L.isConj.θ g) = L.half zq g := congrArg (Units.map _) (D.sqrtEps_eq_iff.2 (by simp))
    have d : algebraMap ℤ_[p] (Qp p) (eps p g) = L.half zq g ^ 2 :=
      (congrArg (fun u : ℤ_[p]ˣ => zq u.1) (D.sqrtEps_spec.1 (Subgroup.inclusion L.le g))).symm.trans (map_pow zq _ 2)
    simp [twist, a, b, c, d]
    field_simp
  · have b : 𝒯.π g = 1 := congrArg Multiplicative.ofAdd (funext z)
    simp [twist, Fields.TotallyRealLayer.half, h.triv g k, b, D.sqrtEps_eq_one (g := Subgroup.inclusion L.le g) (L.mem_of_Ω g.2.1 k).2]
theorem norm_twist (ξ) {η} (h : L.IsReal η) (g) : ‖((𝒯.twist ξ * η) g : Qp p) - 1‖ < 1 := TorAux.norm_twist 𝒯 ξ h g

theorem _root_.ArtinSoluble.D.Fam.extends_seed (Y : Fam D) : Y.Extends Y.x₀.toRingHom := fun m =>
  (Submonoid.closure_le (S := (IsUnit.submonoid (Qp p)).comap Y.x₀.toRingHom)).2
    (fun _ h => ((map_ne_zero_iff _ Y.O_injective).2 h.1).isUnit) m.2
theorem isRep_seed (ξ) {η} (h : L.IsReal η) :
    ((Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ * η)).IsRep ℤ_[p] (𝒯.S ∪ L.ram η) := by
  have ch : Continuous (L.half zq) := (Local.sqrtCyclotomicChar D).continuous.comp (continuous_inclusion L.le)
  have cη : Continuous η := continuous_of_continuousAt_one η (continuousAt_const.congr_of_eventuallyEq (h.isOpen.mem_nhds (one_mem _)))
  have c : Continuous (𝒯.twist ξ * η) := ((ch.mul (ξ.comp 𝒯.π).continuous).mul cη).congr fun g => by
    simp only [twist, Pi.mul_apply, MonoidHom.mul_apply]; rfl
  refine ((Y.isRep_x₀ L).mono fun w k => Or.inl (Set.union_subset 𝒯.modulus.level.2 𝒯.modulus.R_subset k)).twist
    (P.isCont_char ⟨_, c⟩) fun g ⟨w, n, k⟩ => ?_
  have a : 𝒯.π g = 1 := funext fun i => (𝒯.coord i).hom.2.2 w (mt .inl n) g k
  have b : η g = 1 := by_contra fun e => n (.inr ⟨g, k, e⟩)
  have e := D.sqrtEps_eq_one (g := Subgroup.inclusion L.le g) (Place.eps_eq_one_of_mem_I (fun m => n (.inl (𝒯.modulus.level.2 m))) k)
  simp only [MonoidHom.mul_apply, TorAux.twist_apply, Fields.TotallyRealLayer.half, MonoidHom.comp_apply, a, b, e, map_one, mul_one]

variable {𝒯} {χ η : L.G →* Rˣ} {f : Y.𝕋 →+* R}

theorem IsTwist.line (h : 𝒯.IsTwist χ η) (hf : Y.Extends f) (hq : q ∈ 𝒯.Lines) : χ (inK _ q.φ) = 1 ∧
    (∃ ℓ, IsLineMat 1 ((Y.rep L f).twist χ (inK _ q.φ)) ℓ 0 0) ∧ ((Y.rep L f).twist χ (inK _ q.φ)).charpolyRev.eval 1 = 0 ∧
    IsUnit (((Y.rep L f).twist χ (inK _ q.φ)).charpolyRev.derivative.eval 1) := by
  obtain ⟨o, ℓ, l⟩ := LayerAuxiliary.rep_line L hf (φ := inK _ q.φ) (by rw [inK_of_mem hq.1.isFrob.1]; exact hq.2.2.2)
  have e := h.triv _ o hq.2.2.1
  simp only [MatRep.twist_apply, e, Units.val_one, one_smul, true_and]
  exact ⟨⟨ℓ, l⟩, LayerAuxiliary.line_root l⟩

theorem IsTwist.setting (h : 𝒯.IsTwist χ η) (hf : Y.Extends f) (hσ : ∀ n, 0 < n → IsUnit ((χ 𝒯.σ : R) ^ n - 1))
    {U} (hU : U = (Y.rep L f).twist χ) : ∃ M ℓ e, IsLineMat 1 M ℓ 0 0 ∧ M *ᵥ e = e ∧
    TwistSetting U (U.tate ℤ_[p]) {q ∈ 𝒯.Lines | U (inK _ q.φ) = M} ℓ e L.isConj 𝒯.frame (χ 𝒯.σ) ↑(χ 𝒯.σ)⁻¹ := by
  have u : ∀ g, U g = (χ g : R) • Y.rep L f g := fun g => hU ▸ rfl
  have uN : ∀ g : L.G, ↑g ∈ Y.N → U g = (χ g : R) • 1 := fun g n => by rw [u, LayerAuxiliary.rep_N L hf n]
  have tN : ∀ g : L.G, ↑g ∈ Y.N → U.tate ℤ_[p] g = (↑(χ g)⁻¹ : R) • 1 := fun g n => by
    simp [MatRep.tate_apply, epsChar_eq_one (LayerAuxiliary.eps_eq_one_of_toGQ_eq_one n.1), uN g⁻¹ (Y.N.inv_mem n)]
  have cH : ∀ g ∈ 𝒯.frame.H, χ g = 1 := fun g m => Abelianization.commutator_subset_ker χ m.2
  have θσ : χ (𝒯.frame.θ 𝒯.frame.σ) = (χ 𝒯.σ)⁻¹ := eq_inv_of_mul_eq_one_right (Units.ext ((h.conj 𝒯.σ).trans (by
    simp [LayerAuxiliary.eps_eq_one_of_toGQ_eq_one 𝒯.σ_mem.1, h.real _ (LayerAuxiliary.N_Ω 𝒯.σ_mem)])))
  have nσ : ↑(𝒯.frame.θ 𝒯.frame.σ) ∈ Y.N := LayerAuxiliary.N_θ 𝒯.σ_mem
  have un : IsUnit ((χ 𝒯.σ : R) - ↑(χ 𝒯.σ)⁻¹) := by simpa [sub_mul, sq] using (hσ 2 two_pos).mul (χ 𝒯.σ)⁻¹.isUnit
  have l0 : ∀ i, 𝒯.l i L.isConj.φ = 0 := fun i => (𝒯.anti_l i).sq (𝒯.coord i).hom (y := D.g₀) (by simp) rfl
  obtain ⟨o, ℓ, l⟩ := LayerAuxiliary.rep_line L hf (φ := L.isConj.φ) ⟨1, one_mem _, 1, one_mem _, by simp⟩
  have uφ : U L.isConj.φ = Y.rep L f L.isConj.φ := by simp [u, h.triv _ o l0]
  rw [← uφ] at l
  obtain ⟨e, e1, e2⟩ := l.exists_fixed
  refine ⟨_, ℓ, e, l, e2, rfl, fun g m => LayerAuxiliary.eps_eq_one_of_toGQ_eq_one m.1.1,
    ⟨fun g m => by simp [uN g m.1, cH g m], uN _ 𝒯.σ_mem, by rw [uN _ nσ, θσ], by simp, un, ?_⟩,
    ⟨fun g m => by simp [tN g m.1, cH g m], tN _ 𝒯.σ_mem, by rw [tN _ nσ, θσ, inv_inv], by simp, by simpa using un.neg, ?_⟩,
    hσ, e1, by simpa using l.vecMul_φ, ?_, fun x m => ?_⟩
  · exact Submodule.eq_top_iff'.2 (LayerAuxiliary.rep_span L hf _ fun g _ =>
      (Submodule.smul_mem_iff' _ (χ g)).1 (Submodule.subset_span ⟨g, u g⟩))
  · refine Submodule.eq_top_iff'.2 fun A => LayerAuxiliary.rep_span L hf
      ((Submodule.span R (Set.range (U.tate ℤ_[p]))).comap (transposeLinearEquiv _ _ R R).toLinearMap) (fun g _ => ?_) Aᵀ
    refine (Submodule.smul_mem_iff' _ (epsChar _ ℤ_[p] R g⁻¹ * χ g)).1 (Submodule.mem_comap.2 (Submodule.subset_span ⟨g⁻¹, ?_⟩))
    rw [MatRep.tate_apply, inv_inv, u, mul_smul]; rfl
  · rw [MatRep.tate_apply, epsChar_eq_one (by simp [D.eps_g₀]), Units.val_one, one_smul, vecMul_transpose]
    conv_lhs => rw [← e2, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  have st : Steady fun g i => 𝒯.l i g := fun g => eventually_eq (continuous_pi fun i => (𝒯.coord i).hom.2.1).continuousAt
  filter_upwards [near_std, near_le_fresh (fresh_notMem 𝒯.modulus.level.finite), st.near (x * L.isConj.φ),
    near_φ.eventually (LayerAuxiliary.eventually_N Y.toFam _)] with q s fr z n
  have n : q.φ * (D.g₀ * D.g₀)⁻¹ ∈ Y.N := by simpa [mul_assoc] using Y.N.mul_mem n m.1
  have hq : q ∈ 𝒯.Lines := ⟨s, by simpa using fr 1, fun i => by
    rw [congrFun z i, (𝒯.coord i).hom.1, l0, add_zero]
    exact congrArg (fun v : Multiplicative (Fin 𝒯.k → ℤ_[p]) => v.toAdd i)
      (Abelianization.commutator_subset_ker 𝒯.π.toMonoidHom m.2),
    1, one_mem _, _, n, by group⟩
  refine ⟨hq, ?_⟩
  rw [u, (h.line hf hq).1, Units.val_one, one_smul, uφ, ← inv_mul_cancel_right (inK _ q.φ) L.isConj.φ, map_mul,
    LayerAuxiliary.rep_N L hf (by rw [inK_of_mem s.isFrob.1]; exact n), one_mul]

theorem IsTwist.delta (h : 𝒯.IsTwist χ η) (hf : Y.Extends f) {U} (hU : U = (Y.rep L f).twist χ) (γ : L.G) :
    ((1 - (η γ : R) ^ 2) • 1, 0) ∈ Submodule.span R (Set.range fun g => (U g, U.tate ℤ_[p] (𝒯.frame.θ g))) := by
  obtain ⟨T, hT⟩ := LayerAuxiliary.rep_pol L hf L.isConj
  set S := Submodule.span R (Set.range fun g => (U g, U.tate ℤ_[p] (𝒯.frame.θ g)))
  have a : ∀ g, ((η g : R) ^ 2 • Y.rep L f g, T (Y.rep L f g)) ∈ S := fun g => by
    refine (Submodule.smul_mem_iff' _ (epsChar _ ℤ_[p] R (L.isConj.θ g) * χ (L.isConj.θ g)⁻¹)).1
      (Submodule.subset_span ⟨g, Prod.ext ?_ ?_⟩)
    · have e : (epsChar _ ℤ_[p] R (L.isConj.θ g) : R) = algebraMap ℤ_[p] R (eps p g) := by
        rw [epsChar_eq PadicInt.p_nonunit (.id _)]; simp
      simp only [hU, MatRep.twist_apply, Prod.smul_fst, Units.smul_def, smul_smul, Units.val_mul, e, map_inv]
      rw [mul_right_comm, ← h.conj, Units.mul_inv_cancel_right]
    · rw [hU, mul_smul, ← hT]; rfl
  have b : ∀ γ, ((η γ : R) ^ 2 • 1, T 1) ∈ S := fun γ => by
    have := LayerAuxiliary.rep_span L hf (S.comap (((η γ : R) ^ 2 • LinearMap.id).prod T ∘ₗ LinearMap.mulRight R (Y.rep L f γ)))
      (fun g k => by simpa [h.real g k] using a (g * γ)) (Y.rep L f γ⁻¹)
    simpa [← map_mul] using this
  simpa [sub_smul] using sub_mem (b 1) (b γ)

end Torus
end ArtinSoluble.D
