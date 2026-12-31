import Gln.ArtinConjecture.AllFields.GaloisPoints.RepresentationLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.DeepPrimeGenerators
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
noncomputable section
namespace ArtinAllFields.Gal.VersalityProof
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k}
open Matrix


variable {ξ : F.G → k} {X : Set F.G} {T : F.Lev} {σ α β V V' : Type} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem rank_map (Y : Submodule k V) [FiniteDimensional k Y] (f : V →ₗ[k] V') : finrank k (Y.map f) + finrank k ↥(Y ⊓ f.ker) = finrank k Y := by
  rw [← (f.domRestrict Y).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

theorem exists_indep (X Y : Submodule k V) {n} (h : n ≤ finrank k (Y.map X.mkQ)) :
    ∃ f : Fin n → V, (∀ i, f i ∈ Y) ∧ ∀ a : Fin n → k, ∑ i, a i • f i ∈ X → a = 0 := by
  obtain ⟨g, li⟩ := exists_linearIndependent_of_le_finrank h
  choose f m e using fun i => (g i).2
  refine ⟨f, m, fun a h => funext (Fintype.linearIndependent_iff.1 li a (Subtype.ext ?_))⟩
  simpa only [LinearMap.mem_ker, map_sum, map_smul, e, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using X.ker_mkQ.ge h

theorem le_classes (ρ : MatRep F.G ι k) (Y : Submodule k (F.G → ι → k)) [FiniteDimensional k Y] {n} (h : Fintype.card ι + n ≤ finrank k Y) :
    n ≤ finrank k (Y.map (cobd ρ.lin).range.mkQ) := by
  have a := rank_map Y (cobd ρ.lin).range.mkQ
  have b := (Submodule.finrank_mono (inf_le_right (a := Y))).trans (cobd ρ.lin).finrank_range_le
  rw [Submodule.ker_mkQ] at a; rw [finrank_fintype_fun_eq_card] at b; omega

theorem cont_homs (h : ξ ∈ S.homs k) : IsCont A ξ ∧ ∀ g ∈ inertiaOff F.G S.set, ξ g = 0 := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  obtain rfl := funext e
  have lc : IsLocallyConstant fun c => (f c).toAdd := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [((DeepPrimeGenerators.isOpen_pows S.LevelClassGroup).preimage (continuous_div_right' x)).mem_nhds (x := x) (by simp)] with y ⟨u, e⟩
    simp [← eq_div_iff_mul_eq'.1 e]
  have : IsCont A fun c => (f c).toAdd :=
    ⟨_, Submodule.fg_span lc.range_finite, fun c => Submodule.subset_span ⟨c, rfl⟩, fun _ x => (lc.eventually_eq x).mono fun y e => by simp only [e, sub_self, zero_mem]⟩
  exact ⟨this.comp S.toCl.continuous, fun g ⟨_, w, i⟩ => by simp [show S.toCl g = 1 from toCl_inertia w i]⟩

variable (F k) in
theorem sigma_spec : (∀ S : F.Lev, sigma F k ∈ S.homs k) ∧ (∀ g, F.ε g = 1 → sigma F k g = 0) ∧ ∃ g, sigma F k g = 1 := by
  obtain ⟨c, m, su, s, z, -⟩ := F.exists_cyc
  have e g : sigma F k g = ZMod.castHom dvd_rfl k (PadicInt.toZMod (c g)) := by simp [sigma, s]
  exact ⟨fun S => ⟨fun _ _ => by simp only [e, (m S).1, map_add], fun g a => by simp [e, (m S).2 g a]⟩, fun g a => by simp [e, (z g).2 a],
    (su 1).imp fun g a => by simp only [e, a, map_one]⟩

def Fr (ρ : MatRep F.G ι k) (X : Set F.G) : Prop := ∀ x, (∀ g ∈ X, ρ g *ᵥ x = x) → x = 0
theorem fr_iff {w : Place p} : localInv ρ.lin w = ⊥ ↔ Fr ρ {g | ↑g ∈ w.D} := Submodule.eq_bot_iff _
theorem Fr.conj (h : Fr ρ X) (m : F.G) {X'} (l : ∀ g ∈ X, m⁻¹ * (g * m) ∈ X') : Fr ρ X' := fun x e => by
  have := h (ρ m *ᵥ x) fun g a => by simpa only [mulVec_mulVec, ← map_mul, mul_inv_cancel_left] using congr(ρ m *ᵥ $(e _ (l g a)))
  simpa only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec, mulVec_zero] using congr(ρ m⁻¹ *ᵥ $this)
theorem exists_conj (F : Fld E) (w : Place p) : ∃ m : F.G, ∀ g ∈ Dec (F.prime w), ↑(m⁻¹ * (g * m)) ∈ w.D :=
  ⟨⟨_, F.mover_mem w⟩, fun g a => by rw [Dec, Subgroup.mem_subgroupOf, ← F.mover_smul, Place.mem_D_smul] at a; simpa [mul_assoc] using a⟩

variable (A S) in
abbrev W (ρ : MatRep F.G ι k) := ρ.selmerCocyclesTrivialOn A S.set (S.set \ E.P)

variable (A S) in
def IsSplitLiftAlong (ρ : MatRep F.G ι k) (ξ : F.G → k) (b b' : F.G → ι → k) : Prop :=
  (∀ g h, b' (g * h) = b' g + ρ g *ᵥ (b' h + ξ g • b h)) ∧ (∀ i, IsCont A (b' · i)) ∧ (∀ g ∈ inertiaOff F.G S.set, ξ g = 0 → b' g = 0) ∧
    ∀ w ∈ S.set \ E.P, ∃ x, ∀ g : F.G, ↑g ∈ w.D → b' g = ρ g *ᵥ x - x

theorem mem_W {b} : b ∈ W A S ρ ↔ IsSplitLiftAlong A S ρ 0 0 b := by
  simp only [IsSplitLiftAlong, Pi.zero_apply, smul_zero, add_zero, true_implies]
  exact ⟨fun h => ⟨h.1.mul, h.1.cont.apply, h.1.unr, h.2⟩, fun ⟨a, b, c, d⟩ => ⟨{ mul := a, cont := .pi b, unr := c }, d⟩⟩

theorem map_W {M : MatRep F.G σ k} (f : (ι → k) →ₗ[k] σ → k) (e : ∀ g x, M g *ᵥ f x = f (ρ g *ᵥ x)) {b} (h : b ∈ W A S ρ) : f ∘ b ∈ W A S M := by
  obtain ⟨a, -, c, d⟩ := mem_W.1 h
  exact mem_W.2 ⟨by simp [a, e], (h.1.cont.map (f.restrictScalars A)).apply, fun g i z => by simp [c g i z],
    fun w m => let ⟨x, d⟩ := d w m; ⟨f x, fun g i => by simp [d g i, e]⟩⟩

theorem fin_W (h : ρ.IsRep A S.set) : FiniteDimensional k (W A S ρ) :=
  have := Selmer.finite_cocycles (E.complex.mono F.le) S.isLevel h; Submodule.finiteDimensional_inf_left _ _

theorem rank_W (h : ρ.IsRep A S.set) (fr : ∀ w ∈ S, Fr ρ {g | ↑g ∈ w.D}) : finrank k (W A S ρ) = Fintype.card ι + selmerCorank A S ρ := by
  have hZ := IsBalanced.xi F.le S.isLevel
  obtain ⟨n, D, u, -, P, -⟩ := h.exists_square hZ
  obtain ⟨m, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have := Selmer.finrank_H1 hZ.stable (E.nonempty_Pbar.mono hZ.lower) h hv (P.equiv k).finiteDimensional
  rwa [Finset.sum_eq_zero fun i _ => by rw [fr_iff.2 (fr _ (hv.mem i).1), finrank_bot]] at this

theorem unr_W {b} (h : b ∈ W A T ρ) {g} (i : g ∈ inertiaOff F.G S.set) (e : ρ g = 1) : b g = 0 := by
  obtain ⟨w, s, i⟩ := i
  by_cases t : w ∈ T
  · obtain ⟨x, d⟩ := (mem_W.1 h).2.2.2 w ⟨t, fun a => s (wildLev_le S (E.P_subset a))⟩
    simp [d g (w.I_le_D i), e]
  · exact h.1.unr g ⟨w, t, i⟩

def snd : (F.G → ι ⊕ ι → k) →ₗ[k] F.G → ι → k := (LinearMap.funLeft k k Sum.inr).compLeft _

section
variable (h : ξ ∈ S.homs k)
include h
theorem thick_apply (g) : thick ρ ξ g = fromBlocks (ρ g) (ξ g • ρ g) 0 (ρ g) := by rw [thick, dif_pos h.1]; rfl
theorem thick_vec (g x) : thick ρ ξ g *ᵥ x = Sum.elim (ρ g *ᵥ (x ∘ .inl + ξ g • x ∘ .inr)) (ρ g *ᵥ x ∘ .inr) := by
  simp [thick_apply h, fromBlocks_mulVec, mulVec_add, smul_mulVec, mulVec_smul]
theorem thick_rep (r : ρ.IsRep A S.set) : (thick ρ ξ).IsRep A S.set := by
  obtain ⟨c, u⟩ := cont_homs (A := A) h
  refine ⟨r.1, ?_, fun g i => by simp [thick_apply h, r.3 g i, u g i]⟩
  rintro (i | i) (j | j) <;> simp only [thick_apply h]
  exacts [r.2 i j, c.mul (r.2 i j), .const 0, r.2 i j]
theorem Fr.thick (f : Fr ρ X) : Fr (thick ρ ξ) X := fun x e => by
  simp only [thick_vec h] at e
  have a := f (x ∘ .inr) fun g m => congr($(e g m) ∘ Sum.inr)
  have b := f (x ∘ .inl) fun g m => by simpa [a] using congr($(e g m) ∘ Sum.inl)
  rw [← Sum.elim_comp_inl_inr x, a, b]; simp
theorem snd_le : (W A S (thick ρ ξ)).map snd ≤ W A S ρ := by
  rintro _ ⟨b, m, rfl⟩; exact map_W (M := ρ) (LinearMap.funLeft k k Sum.inr) (fun g x => by rw [thick_vec h]; rfl) m
theorem inl_W {b} (m : b ∈ W A S ρ) : (fun g => Sum.elim (b g) 0) ∈ W A S (thick ρ ξ) :=
  map_W ⟨⟨(Sum.elim · 0), fun _ _ => by ext (i | i) <;> simp⟩, fun _ _ => by ext (i | i) <;> simp⟩ (by simp [thick_vec h]) m

theorem rank_snd (r : ρ.IsRep A S.set) (fr : ∀ w ∈ S, Fr ρ {g | ↑g ∈ w.D}) :
    finrank k ((W A S (thick ρ ξ)).map snd) + selmerCorank A S ρ = Fintype.card ι + selmerCorank A S (thick ρ ξ) := by
  have := fin_W (thick_rep h r)
  have K b (m : b ∈ W A S (thick ρ ξ) ⊓ snd.ker) : (b · ∘ .inl) ∈ W A S ρ := by
    obtain ⟨a, c, u, d⟩ := mem_W.1 m.1
    have z g : b g ∘ .inr = 0 := congrFun m.2 g
    refine mem_W.2 ⟨fun _ _ => by ext; simp [a, thick_vec h, z], fun _ => c _, fun g i e => by simp [u g i e], fun w m => ?_⟩
    obtain ⟨x, d⟩ := d w m
    simp only [thick_vec h] at d
    have := fr w m.1 (x ∘ .inr) fun g m => sub_eq_zero.1 (by rw [← z g, d g m]; rfl)
    exact ⟨x ∘ .inl, fun g m => by ext; simp [d g m, this]⟩
  have e : ↥(W A S (thick ρ ξ) ⊓ snd.ker) ≃ₗ[k] W A S ρ :=
    { toFun b := ⟨_, K b b.2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl, invFun b := ⟨_, inl_W h b.2, rfl⟩, right_inv _ := rfl
      left_inv b := by ext g (i | i); exacts [rfl, (congrFun₂ b.2.2 g i).symm] }
  have := rank_map (W A S (thick ρ ξ)) snd
  rw [e.finrank_eq, rank_W r fr, rank_W (thick_rep h r) fun w m => (fr w m).thick h, Fintype.card_sum] at this
  omega
end

theorem level (r : ρ.IsRep A S.set) (fr : ∀ w ∈ S, Fr ρ {g | ↑g ∈ w.D}) (l : S ≤ T) (hT : T.IsDeep) (new : ∀ w ∈ T, w ∉ S → ∃ φ : F.G, ↑φ ∈ w.D ∧ Fr ρ {φ}) :
    selmerCorank A T ρ = selmerCorank A S ρ ∧ ∀ ξ ∈ T.homs k, (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) → selmerCorank A T (thick ρ ξ) = 2 * selmerCorank A S ρ →
      ∀ b ∈ W A S ρ, ∃ b', IsSplitLiftAlong A S ρ ξ b b' := by
  have io : inertiaOff F.G T.set ⊆ inertiaOff F.G S.set := fun g ⟨w, a, c⟩ => ⟨w, fun e => a (l e), c⟩
  have r' : ρ.IsRep A T.set := ⟨r.1, r.2, fun g i => r.3 g (io i)⟩
  have fr' w (t : w ∈ T) : Fr ρ {g | ↑g ∈ w.D} := (em (w ∈ S)).elim (fr w) fun s => let ⟨φ, a, c⟩ := new w t s; c.conj 1 (by simpa using a)
  have e : W A T ρ = W A S ρ := Submodule.ext fun b => by
    constructor <;> intro m <;> obtain ⟨a, c, u, d⟩ := mem_W.1 m
    · exact mem_W.2 ⟨a, c, fun g i _ => unr_W m i (r.3 g i), fun w m => d w ⟨l m.1, m.2⟩⟩
    refine mem_W.2 ⟨a, c, fun g i => u g (io i), fun w m => (em (w ∈ S)).elim (fun s => d w ⟨s, m.2⟩) fun s => ?_⟩
    obtain ⟨φ, hφ, f⟩ := new w m.1 s
    simp only [Fr, Set.mem_singleton_iff, forall_eq] at f
    obtain ⟨x, e : ρ φ *ᵥ x - x = _⟩ := LinearMap.surjective_of_injective (f := (ρ φ).mulVecLin - 1)
      ((injective_iff_map_eq_zero _).2 fun x e => f x (sub_eq_zero.1 e)) (b φ)
    refine ⟨x, fun g hg => sub_eq_zero.1 (f _ ?_)⟩
    have co : φ * g = g * φ := Subtype.ext (((hT.deepLE l).deep w m.1 s).commute ⟨hφ, φ.2⟩ ⟨hg, g.2⟩)
    have := congr(b $co - ρ $co *ᵥ x)
    simp only [a, ← e, Pi.zero_apply, smul_zero, add_zero, map_mul, ← mulVec_mulVec, mulVec_sub] at this ⊢
    linear_combination this
  have s := rank_W r' fr'
  rw [e, rank_W r fr] at s
  refine ⟨by omega, fun ξ h van two b m => ?_⟩
  have := fin_W r'
  obtain ⟨b, m, rfl⟩ := (Submodule.eq_of_le_of_finrank_le (snd_le (A := A) (ρ := ρ) h) (by have := rank_snd h r' fr'; rw [rank_W r' fr']; omega)).ge (e.ge m)
  obtain ⟨a, c, -, d⟩ := mem_W.1 ‹b ∈ _›
  refine ⟨(b · ∘ .inl), fun _ _ => ?_, fun _ => c _, fun g i z => ?_, fun w m => ?_⟩
  · simp only [a, Pi.zero_apply, smul_zero, add_zero, thick_vec h]; rfl
  · simp [unr_W (A := A) (T := T) (ρ := thick ρ ξ) (b := b) ‹_› i (by simp [thick_apply h, z, r.3 g i])]
  obtain ⟨x, d⟩ := d w ⟨l m.1, m.2⟩
  obtain ⟨f, e⟩ := T.mem_homs_iff.1 h
  have := (DeepPrimeGenerators.forall_dec (fun c => (f c).toAdd = 0) w).2 fun g a => e g ▸ van _ (S.prime_mem_primes.2 m.1) g a
  exact ⟨x ∘ .inl, fun g m => by ext; simp [d g m, thick_vec h, e, this g m]⟩

open Kronecker in
theorem Fr.kron (f : Fr ρ X) {M : MatRep F.G (ι × σ) k} {N : Matrix σ σ k} (sq : N * N = 0) (ξ : F.G → k) (e : ∀ g, M g = ρ g ⊗ₖ (1 + ξ g • N)) : Fr M X := by
  refine vec_bijective.2.forall.2 fun x h => ?_
  simp only [e, kronecker_mulVec_vec, vec_inj] at h
  have K (y : Matrix σ ι k) (h : ∀ g ∈ X, y * (ρ g)ᵀ = y) : y = 0 :=
    funext fun s => f _ fun g m => (vecMul_transpose _ _).symm.trans (congrFun (h g m) s)
  have := K (N * x) fun g m => by simpa [← Matrix.mul_assoc, Matrix.mul_add, sq] using congr(N * $(h g m))
  rw [K x fun g m => by simpa [Matrix.add_mul, this] using h g m]; rfl

def fst (a : α) (i : ι) : ι × (α ⊕ β ⊕ β) := (i, .inl a)
def two (a : β) : ι ⊕ ι → ι × (α ⊕ β ⊕ β) := Sum.elim (·, .inr (.inl a)) (·, .inr (.inr a))
def glue (x : α → ι → k) (y : β → ι ⊕ ι → k) (s : ι × (α ⊕ β ⊕ β)) : k := s.2.elim (x · s.1) (Sum.elim (y · (.inl s.1)) (y · (.inr s.1)))
def split : ((α → ι → k) × (β → ι ⊕ ι → k)) ≃ₗ[k] (ι × (α ⊕ β ⊕ β) → k) := .symm
  { toFun x := (fun a => x ∘ fst a, fun a => x ∘ two a), map_add' _ _ := rfl, map_smul' _ _ := rfl, invFun x := glue x.1 x.2
    left_inv _ := by ext ⟨i, a | a | a⟩ <;> rfl
    right_inv _ := Prod.ext rfl (by ext a (i | i) <;> rfl) }

open Kronecker in
variable (α β) in
theorem exists_sum (r : ρ.IsRep A S.set) (h : ξ ∈ S.homs k) : ∃ M : MatRep F.G (ι × (α ⊕ β ⊕ β)) k, M.IsRep A S.set ∧
    (∀ g, ξ g = 0 → M g = blockDiagonal fun _ => ρ g) ∧ (∀ X, Fr ρ X → Fr M X) ∧ (∀ X, Fr ρ.dual X → Fr M.dual X) ∧
    ∀ g x, M g *ᵥ split x = split (fun a => ρ g *ᵥ x.1 a, fun a => thick ρ ξ g *ᵥ x.2 a) := by
  obtain ⟨c, u⟩ := cont_homs (A := A) h
  let N : Matrix (α ⊕ β ⊕ β) (α ⊕ β ⊕ β) k := fromBlocks 0 0 0 (fromBlocks 0 1 0 0)
  have sq : N * N = 0 := by simp [N, fromBlocks_multiply]
  obtain ⟨M, e⟩ : ∃ M : MatRep F.G _ k, ∀ g, M g = ρ g ⊗ₖ (1 + ξ g • N) :=
    ⟨⟨⟨fun g => ρ g ⊗ₖ (1 + ξ g • N), by simp [h.2 1 (one_mem _)]⟩,
      fun _ _ => by simp [← mul_kronecker_mul, h.1, add_smul, mul_add, add_mul, sq, add_assoc]⟩, fun _ => rfl⟩
  refine ⟨M, ⟨r.1, fun i j => by simp only [e]; exact (r.2 _ _).mul ((IsCont.const _).add (c.mul (.const _))), fun g i => by simp [e, r.3 g i, u g i]⟩,
    fun g z => by simp [e, z, kronecker_one], fun X f => f.kron sq ξ e, fun X f => f.kron (N := Nᵀ) (by rw [← transpose_mul, sq]; rfl) (ξ ·⁻¹) fun g => ?_, fun g x => ?_⟩
  · simp [e, ← kroneckerMap_transpose]
  · change _ *ᵥ glue _ _ = glue _ _
    ext ⟨i, a | a | a⟩ <;> simp [e, glue, thick_apply h, mulVec, dotProduct, Fintype.sum_prod_type, N, one_apply, Finset.sum_add_distrib, mul_comm (ξ g)]

section
variable {M : MatRep F.G (ι × (α ⊕ β ⊕ β)) k} {ρ' : MatRep F.G (ι ⊕ ι) k} (e : ∀ g x, M g *ᵥ split x = split (fun a => ρ g *ᵥ x.1 a, fun a => ρ' g *ᵥ x.2 a))
include e
theorem arrow_sum {b b' : α → _} {c c' : β → _} (hb : ∀ a, IsSplitLiftAlong A S ρ ξ (b a) (b' a)) (hc : ∀ a, IsSplitLiftAlong A S ρ' ξ (c a) (c' a)) :
    IsSplitLiftAlong A S M ξ (fun g => split ((b · g), (c · g))) fun g => split ((b' · g), (c' · g)) := by
  simp only [IsSplitLiftAlong, forall_and] at hb hc
  refine ⟨fun g h => by simp only [← map_smul, ← map_add, e, hb.1, hc.1]; rfl, ?_, fun g i z => ?_, fun w m => ?_⟩
  · rintro ⟨i, a | a | a⟩; exacts [hb.2.1 a i, hc.2.1 a (.inl i), hc.2.1 a (.inr i)]
  · simp only [hb.2.2.1 _ g i z, hc.2.2.1 _ g i z]; exact map_zero _
  choose x hx using fun a => hb.2.2.2 a w m
  choose y hy using fun a => hc.2.2.2 a w m
  exact ⟨split (x, y), fun g d => by simp only [e, ← map_sub, hx _ g d, hy _ g d]; rfl⟩

theorem rank_sum (r : ρ.IsRep A S.set) (r' : ρ'.IsRep A S.set) (h : M.IsRep A S.set) :
    Fintype.card α * finrank k (W A S ρ) + Fintype.card β * finrank k (W A S ρ') ≤ finrank k (W A S M) := by
  have := fin_W r; have := fin_W r'; have := fin_W h
  let f : (α → W A S ρ) × (β → W A S ρ') →ₗ[k] F.G → (α → ι → k) × (β → ι ⊕ ι → k) :=
    ⟨⟨fun x g => (fun a => (x.1 a).1 g, fun a => (x.2 a).1 g), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective (f := (split.toLinearMap.compLeft _ ∘ₗ f).codRestrict (W A S M) fun x => mem_W.2 (by
    have := arrow_sum e (fun a => mem_W.1 (x.1 a).2) fun a => mem_W.1 (x.2 a).2
    simp only [IsSplitLiftAlong, Pi.zero_apply, zero_smul] at this ⊢; exact this)) fun x y h =>
      have h g : f x g = f y g := split.injective congr($h.1 g)
      Prod.ext (funext fun a => Subtype.ext (funext fun g => congr($(h g).1 a))) (funext fun a => Subtype.ext (funext fun g => congr($(h g).2 a)))
end

theorem pair_zero (r : ρ.IsRep A S.set) {b b' c} (h : IsSplitLiftAlong A S ρ ξ b b') (hc : c ∈ (ρ.tate A).selmerCocyclesTrivialOn A S.set (S.set \ (S.set \ E.P))) {v} (m : v ∈ S.primes)
    (z : ∀ g ∈ Dec v, ξ g = 0) : pairAt A b' c v = 0 := by
  replace m := S.mem_primes.1 m
  let j : Tate.Loc F.G v.place →* F.G := ⟨⟨Tate.loc v.place id, rfl⟩, fun _ _ => rfl⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have d g : j g ∈ Dec v := by first | exact g.2.1 | exact g.2.2
  by_cases w : v.place ∈ S.set \ E.P
  · obtain ⟨x, e⟩ := h.2.2.2 _ w
    rw [pairAt, show Tate.loc v.place b' = cobd (ρ.loc v.place).lin x from funext fun g => e (j g) (d g)]
    exact (r.isTate _).pair_cobd (K := F.K) x (Tate.loc_mem hc.1 _)
  · obtain ⟨x, e⟩ := hc.2 _ ⟨m, w⟩
    rw [pairAt, show Tate.loc v.place c = cobd ((ρ.tate A).loc v.place).lin x from funext fun g => e (j g) (d g)]
    exact (r.isTate _).pair_cobd' (K := F.K) (h := Tate.loc v.place b')
      { mul := fun x y => (h.1 (j x) (j y)).trans (by rw [z _ (d x), zero_smul, add_zero]; rfl), cont := (IsCont.pi h.2.1).comp cj, unr := nofun } x

theorem on_gamma (z : ∀ g, F.ε g = 1 → ξ g = 0) {b f : F.G → ι → k} (mul : ∀ g h, f (g * h) = f g + ρ g *ᵥ (f h + ξ g • b h)) {m} (e : ∀ h, F.ε h = 1 → f h = ρ h *ᵥ m - m) (g) :
    ∃ x, f g = ρ g *ᵥ x + (ρ g *ᵥ m - m) ∧ ∀ h, F.ε h = 1 → ξ g • b h = ρ h *ᵥ x - x := by
  have u := (Group.isUnit g).map ρ
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 u (f g - (ρ g *ᵥ m - m))
  replace hx := eq_add_of_sub_eq hx.symm
  refine ⟨x, hx, fun h ε => mulVec_injective_iff_isUnit.2 u ?_⟩
  have := mul (g * h * g⁻¹) g
  have ε' : F.ε (g * h * g⁻¹) = 1 := by simpa using ε
  rw [inv_mul_cancel_right, e _ ε', z _ ε', mul, e h ε, hx] at this
  simp only [zero_smul, add_zero, mulVec_add, mulVec_sub, mulVec_mulVec, ← map_mul, inv_mul_cancel_right] at this ⊢
  linear_combination this

theorem versal (hρ : ρ.IsRep A S.set) (pl : Plain ρ) (hF : F.F1) (hS : S.L1)
    (h0 : ∀ v ∈ S.primes, localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥) :
    ∀ᶠ T in big F, S ≤ T → (∀ w ∈ T.primes \ S.primes, (ρ (frob w) - 1).det ≠ 0) →
      IsVersal A T ρ {g | ∃ v ∈ S.primes, g ∈ Dec v} := by
  obtain ⟨hs, sΓ, γ, s1⟩ := sigma_spec F k
  replace hs := hs S
  have Fw w (m : w ∈ S) : Fr ρ {g | ↑g ∈ w.D} ∧ Fr ρ.dual {g | ↑g ∈ w.D} :=
    let ⟨c, l⟩ := exists_conj F w; (h0 _ (S.prime_mem_primes.2 m)).imp (fun a => (fr_iff.1 a).conj c l) fun a => (fr_iff.1 a).conj c l
  have fr w m := (Fw w m).1
  have fr' w m := (fr w m).thick hs
  have r' := thick_rep hs hρ
  have := fin_W hρ; have := fin_W r'
  have fΓ x (h : ∀ g, F.ε g = 1 → ρ g *ᵥ x - x = 0) : x = 0 :=
    let ⟨g, a, e⟩ := (pl.dense hρ).1.meets; eq_zero_of_mulVec_eq_zero a (by simpa [sub_mulVec] using h g e)
  have cb b (h : b ∈ W A S ρ) m (e : ∀ h, F.ε h = 1 → b h = ρ h *ᵥ m - m) : b ∈ (cobd ρ.lin).range := ⟨m, funext fun g => by
    obtain ⟨x, a, c⟩ := on_gamma (fun _ _ => rfl) (mem_W.1 h).1 e g
    rw [a, fΓ x fun g e => by simp [← c g e]]; simp⟩
  have rL := rank_snd hs hρ fr
  have lL := snd_le (A := A) (ρ := ρ) hs
  have bL : (cobd ρ.lin).range ≤ (W A S (thick ρ (sigma F k))).map snd := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, r'.range_cobd_le _ ⟨Sum.elim 0 x, rfl⟩, by ext; simp [snd, thick_vec hs]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Submodule.finrank_mono bL)
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => fΓ x fun g _ => congrFun e g), finrank_fintype_fun_eq_card] at hn
  obtain ⟨c₀, mc, ic⟩ := exists_indep _ _ (le_classes ρ _ hn.ge)
  choose c mc ec using mc
  obtain rfl := funext ec
  have rQ := rank_map (W A S ρ) ((W A S (thick ρ (sigma F k))).map snd).mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.2 lL, rank_W hρ fr] at rQ
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n ≤ selmerCorank A S ρ by omega)
  have hm' : selmerCorank A S (thick ρ (sigma F k)) = n + m + n := by omega
  obtain ⟨b, mb, ib⟩ := exists_indep ((W A S (thick ρ (sigma F k))).map snd) (W A S ρ) (n := m) (by omega)
  obtain ⟨M, hM, MΓ, fM, fM', e⟩ := exists_sum (Fin m) (Fin n) hρ hs
  have := fin_W hM
  have td := tate_eq_dual (A := A) hρ.1 M
  have du := Selmer.finrank_Sel_regular F.odd (IsBalanced.xi F.le S.isLevel) hM (Q := ∅) (w := Empty.elim) ⟨nofun, nofun, nofun⟩ (Set.empty_subset _)
    (fun w a => fr_iff.2 (fM _ (fr w a.1))) fun w a => by rw [td]; exact fr_iff.2 (fM' _ (Fw w a.1.1).2)
  rw [Finset.sum_of_isEmpty, add_zero] at du
  obtain ⟨d, md, id⟩ := exists_indep _ _ ((le_classes M (W A S M) (n := (n + m) ^ 2 + n ^ 2) (le_of_eq_of_le
    (by rw [rank_W hρ fr, rank_W r' fr', hm, hm']; simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring) (rank_sum e hρ r' hM))).trans du.le)
  have B := arrow_sum e (fun a => mem_W.1 (mb a)) fun a => mem_W.1 (mc a)
  have mB : (fun g => split ((b · g), (c · g))) ∈ W A S M := mem_W.2 (by simpa only [IsSplitLiftAlong, Pi.zero_apply, zero_smul] using B)
  have H := pl.eventually_moves hρ hF hS hM (fun g a => MΓ g (sΓ g a)) mB.1 (fun a x h => by
      obtain ⟨y, ey⟩ : ∃ y, y = ∑ j, a (.inl j) • b j + ∑ j, a (.inr (.inr j)) • snd (c j) := ⟨_, rfl⟩
      have mL (a : Fin n → k) : ∑ j, a j • snd (c j) ∈ (W A S (thick ρ (sigma F k))).map snd := Submodule.sum_smul_mem _ _ fun j _ => ⟨_, mc j, rfl⟩
      have my : y ∈ W A S ρ := ey ▸ add_mem (Submodule.sum_smul_mem _ _ fun j _ => mb j) (lL (mL _))
      obtain ⟨u, mu, e₁, e₂⟩ : ∃ u ∈ W A S (thick ρ (sigma F k)), snd u = ∑ j, a (.inr (.inl j)) • snd (c j) ∧ ∀ g, F.ε g = 1 → u g ∘ .inl = ρ g *ᵥ x - x :=
        ⟨_, add_mem (inl_W hs my) (Submodule.sum_smul_mem (t := .univ) _ (fun j => a (.inr (.inl j))) fun j _ => mc j), by ext; simp [snd],
          fun g ε => funext fun i => by rw [← h g ε]; simp [ey, snd, split, glue]; ring⟩
      obtain ⟨x', -, k⟩ := on_gamma (f := (u · ∘ .inl)) (b := snd u) sΓ
        (fun _ _ => by simp only [(mem_W.1 mu).1, Pi.zero_apply, smul_zero, add_zero, thick_vec hs]; rfl) e₂ γ
      have a₂ := congrFun (ic _ (e₁ ▸ cb _ (lL ⟨u, mu, rfl⟩) x' fun g ε => by rw [← k g ε, s1, one_smul]))
      have k := cb y my x fun g ε => funext fun i => by rw [← h g ε]; simp [ey, snd, split, glue, a₂]
      rw [ey] at k
      have a₁ := congrFun (ib _ ((Submodule.add_mem_iff_left _ (mL _)).1 (bL k)))
      simp only [a₁, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at k
      ext (j | j | j); exacts [a₁ j, a₂ j, congrFun (ic _ k) j])
    (c := d) (fun i => by rw [← td]; exact (md i).1) (by rw [← td]; exact id) fun i v m => pair_zero hM B (md i) m fun _ _ => rfl
  filter_upwards [H, eventually_deep] with T H hT l reg
  obtain ⟨ξ, inj, H⟩ := H l
  have new w (t : w ∈ T) (s : w ∉ S) : ∃ φ : F.G, ↑φ ∈ w.D ∧ Fr ρ {φ} := by
    obtain ⟨c, l⟩ := exists_conj F w
    exact ⟨_, l _ (frob_mem _), Fr.conj (X := {frob (F.prime w)}) (fun x h => eq_zero_of_mulVec_eq_zero
      (reg _ (Finset.mem_sdiff.2 ⟨T.prime_mem_primes.2 t, mt S.prime_mem_primes.1 s⟩)) (by simp [sub_mulVec, h _ rfl])) c (by rintro _ rfl; rfl)⟩
  obtain ⟨e₁, L₁⟩ := level hρ fr l hT new
  obtain ⟨e₂, L₂⟩ := level r' fr' l hT fun w t s => (new w t s).imp fun _ a => ⟨a.1, a.2.thick hs⟩
  refine ⟨n + m, n, ξ.range, e₁.trans hm, e₂.trans hm', ?_, (LinearMap.finrank_range_of_inj inj).trans (by simp), ?_, ?_⟩ <;>
    rintro _ ⟨a, rfl⟩ <;> obtain ⟨h, van, unr, H⟩ := H a
  · exact h
  · exact fun g ⟨v, m, d⟩ => van v m g d
  intro t₁ t₂
  choose b' hb using fun j => L₁ _ h van (by rw [t₁, hm]) _ (mb j)
  choose c' hc using fun j => L₂ _ h van (by rw [t₂, hm']) _ (mc j)
  have B := arrow_sum e hb hc
  obtain rfl : a = 0 := funext fun i => (H _ ⟨B.1, .pi B.2.1, fun g i =>
    ⟨B.2.2.1 g (i.imp fun w k => ⟨fun s => k.1 (.inl (S.prime_mem_primes.2 s)), k.2⟩) (unr g i), unr g i⟩⟩ i).symm.trans
      (Finset.sum_eq_zero fun v m => pair_zero hM B (md i) m (van v m))
  exact map_zero ξ

end ArtinAllFields.Gal.VersalityProof
