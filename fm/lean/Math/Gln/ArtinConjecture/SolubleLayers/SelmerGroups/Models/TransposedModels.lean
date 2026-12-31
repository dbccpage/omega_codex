import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferToAllCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferOfModules
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FiniteRingModels

noncomputable section

open Function Matrix IsLocalRing MulOpposite MonoidAlgebra

namespace ArtinSoluble.Model

open Net FinModel

variable {p : ℕ} {G I I' Λ X X' m n : Type} [Group G] [TopologicalSpace G] [Ring Λ] [AddCommGroup X] [AddCommGroup X']
  {H : Subgroup G} [Fintype n]

def fam (e : Eqns G I) (r : G →* Λ) : Fam Λ I := fun M _ _ =>
  { carrier := {b | e.Sol ℤ (fun g => act M r g) b}
    zero_mem' := ⟨by simp, fun _ _ => .const 0⟩
    add_mem' := fun a b => ⟨fun l hl => by
      simp only [Pi.add_apply, _root_.map_add, smul_add, List.sum_map_add, a.1 l hl, b.1 l hl, add_zero],
      fun γ h => (a.2 γ h).add (b.2 γ h)⟩
    smul_mem' := fun c b (a : e.Sol ℤ (fun g => act M r g) b) =>
      a.map (a' := fun g => act M r g) (LinearMap.lsmul ℤ M c) fun g x => ((act M r g).map_smul c x).symm }

variable (p) in
structure IsStageRing (s : Stage H) (f : MonoidAlgebra ℤ G →+* Λ) : Prop where
  surj : Surjective f
  torsion : ((p ^ s.k : ℕ) : Λ) = 0
  trivial : ∀ g ∈ s.U, f (.of ℤ G g) = 1
  lift : ∀ (E : Type) [Ring E] (r : G →* E), ((p ^ s.k : ℕ) : E) = 0 → (∀ g ∈ s.U, r g = 1) →
    ∃ φ : Λ →+* E, ∀ g, φ (f (.of ℤ G g)) = r g

abbrev onG (f : MonoidAlgebra ℤ G →+* Λ) : G →* Λ := f.toMonoidHom.comp (MonoidAlgebra.of ℤ G)

omit [TopologicalSpace G] in
theorem act_onG_asAlgebraHom (f : MonoidAlgebra ℤ G →+* Λ) [Module Λ X] (c : MonoidAlgebra ℤ G) (x : X) :
    (act X (onG f)).asAlgebraHom c x = f c • x := by
  have : (act X (onG f)).asAlgebraHom.toRingHom = (Module.toModuleEnd ℤ X).comp f :=
    ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun g => (act X (onG f)).asAlgebraHom_of g)
  exact congr($this c x)

namespace IsStageRing

variable {s : Stage H} {f : MonoidAlgebra ℤ G →+* Λ}

theorem mod (h : IsStageRing p s f) (X : Type) [AddCommGroup X] [Module Λ X] [Finite X] : s.Mod p (act X (onG f)) :=
  ⟨‹_›, FinModel.nsmul_eq_zero h.torsion, fun g hg x => (congrArg (· • x) (h.trivial g hg)).trans (one_smul _ _)⟩

theorem exists_module (h : IsStageRing p s f) {π : Representation ℤ G X} (hπ : s.Mod p π) :
    ∃ _ : Module Λ X, act X (onG f) = π := by
  obtain ⟨φ, hφ⟩ := h.lift (Module.End ℤ X) π (LinearMap.ext hπ.torsion) fun g hg => LinearMap.ext (hπ.trivial g hg)
  exact ⟨Module.compHom X φ, MonoidHom.ext hφ⟩

theorem modelsOn (h : IsStageRing p s f) {e : Eqns G I} {D : Matrix m n Λ} {u : Matrix I n Λ}
    (P : FinPresents (fam e (onG f)) D u) {D' : Matrix m n (MonoidAlgebra ℤ G)} {u' : I → n → MonoidAlgebra ℤ G}
    (hD : ∀ i j, f (D' i j) = D i j) (hu : ∀ i j, f (u' i j) = u i j) {π : Representation ℤ G X} (hπ : s.Mod p π) :
    ModelsOn π {b | e.Sol ℤ (fun g => π g) b} D' u' := by
  obtain ⟨_, rfl⟩ := h.exists_module hπ
  have := hπ.finite
  simp only [ModelsOn, groupRingDot, act_onG_asAlgebraHom, hD, hu]
  have := P X
  simp only [funext_iff] at this
  exact this

theorem isLE (h : IsStageRing p s f) {e : Eqns G I} {t : m → I}
    (hT : ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
      ∀ b, e.Sol ℤ (fun g => π g) b → (∀ j, b (t j) = 0) → b = 0) : IsLE (fam e (onG f)) t where
  map {M M'} _ _ _ _ _ _ φ b (a : e.Sol ℤ (fun g => act M (onG f) g) b) :=
    a.map (a' := fun g => act M' (onG f) g) (φ.restrictScalars ℤ) fun _ _ => φ.map_smul _ _
  comap {M M'} _ _ _ _ _ _ φ b i a :=
    Eqns.Sol.comap (e := e) (b := b) (a := fun g => act M (onG f) g) (a' := fun g => act M' (onG f) g)
      (φ.restrictScalars ℤ) i a fun _ _ => φ.map_smul _ _
  det {M} _ _ _ b := hT M _ (h.mod M) b

end IsStageRing

variable [Fact p.Prime] (ε : G →* ℤ_[p]ˣ)

def epsMod (k : ℕ) : G →* ZMod (p ^ k) := (PadicInt.toZModPow k).toMonoidHom.comp ((Units.coeHom _).comp ε)

def anti (k : ℕ) : MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ G :=
  liftNC (Int.castAddHom _) fun g => (epsMod ε k g).val • MonoidAlgebra.of ℤ G g⁻¹

omit [TopologicalSpace G] in
theorem anti_of (k : ℕ) (g : G) : anti ε k (.of ℤ G g) = (epsMod ε k g).val • MonoidAlgebra.of ℤ G g⁻¹ := by simp [anti]

structure StageDual (s : Stage H) (π : Representation ℤ G X) (π' : Representation ℤ G X')
    (B : X →+ X' →+ ZMod (p ^ s.k)) : Prop where
  eps : ∀ g ∈ s.U, epsMod ε s.k g = 1
  left : s.Mod p π
  right : s.Mod p π'
  equiv : ∀ g x y, B (π g x) (π' g y) = epsMod ε s.k g * B x y
  sepLeft : ∀ x, (∀ y, B x y = 0) → x = 0
  sepRight : ∀ y, (∀ x, B x y = 0) → y = 0

variable (p H) in
def FinSol (e : Eqns G I) : Prop :=
  ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π → {b | e.Sol ℤ (fun g => π g) b}.Finite

variable (H) in
structure Counts (e : Eqns G I) (e' : Eqns G I') (a b : ℕ) : Prop where
  left : FinSol p H e
  right : FinSol p H e'
  card : ∀ (s : Stage H) (X X' : Type) [AddCommGroup X] [AddCommGroup X'] (π : Representation ℤ G X)
    (π' : Representation ℤ G X') B, StageDual ε s π π' B →
    Nat.card {x // e.Sol ℤ (fun g => π g) x} * Nat.card X ^ a = Nat.card {x // e'.Sol ℤ (fun g => π' g) x} * Nat.card X ^ b

variable {ε} [IsTopologicalGroup G] [CompactSpace G]

variable (p) in
theorem exists_stageRing (s : Stage H) :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Finite Λ) (f : MonoidAlgebra ℤ G →+* Λ), IsStageRing p s f := by
  refine ⟨MonoidAlgebra (ZMod (p ^ s.k)) (G ⧸ s.U.toSubgroup), inferInstance, Module.finite_of_finite (ZMod (p ^ s.k)),
    (mapRingHom _ (Int.castRingHom _)).comp (mapDomainRingHom ℤ (QuotientGroup.mk' _)), fun x => ?_, ?_, fun g hg => ?_,
    fun E _ r h1 h2 => ?_⟩
  · rw [← RingHom.mem_range]
    induction x using induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single g c =>
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
      exact ⟨.single g.out c, by simp⟩
  · rw [← _root_.map_natCast (algebraMap (ZMod (p ^ s.k)) _), ZMod.natCast_self, _root_.map_zero]
  · simp [(QuotientGroup.eq_one_iff g).2 hg, MonoidAlgebra.one_def]
  · let _ := ZMod.algebra' E (ringChar E) (ringChar.dvd h1)
    exact ⟨(MonoidAlgebra.lift (ZMod (p ^ s.k)) E _ (QuotientGroup.lift s.U.toSubgroup r h2)).toRingHom, fun g => by simp; rfl⟩

theorem IsStageRing.op {s : Stage H} {f : MonoidAlgebra ℤ G →+* Λ} (h : IsStageRing p s f)
    (hε : ∀ g ∈ s.U, epsMod ε s.k g = 1) : ∃ f' : MonoidAlgebra ℤ G →+* Λᵐᵒᵖ, IsStageRing p s f' ∧
      (∀ g, onG f' g = op ((epsMod ε s.k g).val • onG f g⁻¹)) ∧ ∀ x, f' (anti ε s.k x) = op (f x) := by
  have k : ∀ (E : Type) [Ring E] (r : G →* E), ((p ^ s.k : ℕ) : E) = 0 → (∀ g ∈ s.U, r g = 1) → ∃ r' : G →* Eᵐᵒᵖ,
      (∀ g ∈ s.U, r' g = 1) ∧ (∀ g, r' g = .op ((epsMod ε s.k g).val • r g⁻¹)) ∧
      ∀ g, (epsMod ε s.k g).val • r' g⁻¹ = .op (r g) := fun E _ r h1 h2 => by
    let _ := ZMod.algebra' E (ringChar E) (ringChar.dvd h1)
    simp only [← Nat.cast_smul_eq_nsmul (ZMod (p ^ s.k)), ZMod.natCast_zmod_val]
    exact ⟨⟨⟨fun g => .op (epsMod ε s.k g • r g⁻¹), by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩,
      fun g hg => by simp [hε g hg, h2 _ (inv_mem hg)], fun _ => rfl, fun g => by simp [smul_smul, ← _root_.map_mul]⟩
  obtain ⟨r', h1, h2, h3⟩ := k Λ (onG f) h.torsion h.trivial
  obtain ⟨f', e⟩ : ∃ f' : MonoidAlgebra ℤ G →+* Λᵐᵒᵖ, ∀ g, f' (.of ℤ G g) = r' g :=
    ⟨(MonoidAlgebra.lift ℤ _ G r').toRingHom, by simp⟩
  have a : ∀ x, f' (anti ε s.k x) = .op (f x) := fun x =>
    induction_on (motive := fun x => f' (anti ε s.k x) = .op (f x)) x (fun g => by rw [anti_of, map_nsmul, e, h3]; rfl)
      (fun a b ha hb => by simp [ha, hb]) fun c a ha => by rw [map_zsmul, map_zsmul, map_zsmul, ha]; rfl
  refine ⟨f', ⟨fun y => ?_, congrArg MulOpposite.op h.torsion, fun g hg => (e g).trans (h1 g hg), fun E _ r a b => ?_⟩,
    fun g => (e g).trans (h2 g), a⟩
  · obtain ⟨x, hx⟩ := h.surj y.unop
    exact ⟨anti ε s.k x, by rw [a, hx]; rfl⟩
  · obtain ⟨r₁, k1, -, k3⟩ := k E r a b
    obtain ⟨φ, hφ⟩ := h.lift _ r₁ (congrArg MulOpposite.op a) k1
    refine ⟨(RingEquiv.opOp E).symm.toRingHom.comp (RingHom.op φ), fun g => op_injective ?_⟩
    rw [e, h2, ← k3, ← hφ, ← map_nsmul φ]; rfl

theorem dualises (q : ℕ) [NeZero q] : Dualises (ZMod q) q := fun M _ _ h => by
  have : HasEnoughRootsOfUnity (Multiplicative (ZMod q)) q :=
    ⟨⟨.ofAdd 1, by simpa using IsPrimitiveRoot.orderOf (Multiplicative.ofAdd (1 : ZMod q))⟩,
      have := (toUnits (G := Multiplicative (ZMod q))).isCyclic.1 inferInstance; inferInstance⟩
  have := HasEnoughRootsOfUnity.of_dvd (Multiplicative (ZMod q))
    (Monoid.exponent_dvd_of_forall_pow_eq_one (G := Multiplicative M) (n := q) h)
  exact (Nat.card_congr (AddMonoidHom.toMultiplicative.trans (MulEquiv.monoidHomCongrRightEquiv toUnits))).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative M) (Multiplicative (ZMod q)))

variable {e : Eqns G I} {e' : Eqns G I'} {a b : ℕ}

theorem Counts.exists_model [Nonempty I] (h : Counts H ε e e' a b) (hH : QuotientIsVirtuallyProP p H) (hε : Continuous ε) (hHε : H ≤ ε.ker) :
    ∃ (c : ℕ) (D : Stage H → Matrix (Fin (c + a)) (Fin (c + b)) (MonoidAlgebra ℤ G)) (u u' : _),
      e.IsModel p D u ∧ e'.IsModel p (fun s => (D s)ᵀ.map (anti ε s.k)) u' := by
  obtain ⟨T, hT⟩ := e.exists_determining hH h.left
  obtain ⟨T', hT'⟩ := e'.exists_determining hH h.right
  suffices ∀ s : Stage H, ∃ (D : Matrix (Fin (T.card + a)) (Fin (T.card + b)) (MonoidAlgebra ℤ G)) (u u' : _),
      ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
        ModelsOn π {b | e.Sol ℤ (fun g => π g) b} D u ∧
        ModelsOn π {b | e'.Sol ℤ (fun g => π g) b} (Dᵀ.map (anti ε s.k)) u' by
    choose D u u' h1 h2 using this
    exact ⟨_, D, u, u', h1, h2⟩
  intro s₀
  have c : Continuous (epsMod ε s₀.k) := IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => (isCont_self_iff.1
      (IsCont.padic (A := ℤ_[p]) PadicInt.p_nonunit (.id _) (Units.continuous_val.comp hε)) s₀.k t).mono fun g h => by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff] at h
        exact h
  let s : Stage H := ⟨s₀.k, s₀.U ⊓ ⟨⟨(epsMod ε s₀.k).ker, (isOpen_discrete {1}).preimage c⟩, MonoidHom.normal_ker _⟩,
    fun g hg => ⟨s₀.le hg, show epsMod ε s₀.k g = 1 by simp [epsMod, show ε g = 1 from hHε hg]⟩⟩
  obtain ⟨Λ, _, _, f, hf⟩ := exists_stageRing p s
  obtain ⟨f', hf', h1, h2⟩ := hf.op (ε := ε) fun g hg => hg.2
  obtain ⟨D, u, u', P, P'⟩ := FinModel.exists_model (l := Fin (T.card + a)) (dualises (p ^ s.k)) hf.torsion
    (hf.isLE (e := e) (t := Fin.append (fun i => (T.equivFin.symm i : I)) fun _ : Fin b => Classical.arbitrary I)
      fun X _ π hπ x hx h0 => hT s X π hπ x hx fun t ht => by simpa using h0 (Fin.castAdd b (T.equivFin ⟨t, ht⟩)))
    (hf'.isLE (e := e') (t := fun t : T' => t) fun X _ π hπ x hx h0 => hT' s X π hπ x hx fun t ht => h0 ⟨t, ht⟩)
    fun M M' _ _ _ _ _ _ B hB => by
      rw [Nat.card_fin, Nat.card_fin, pow_add, pow_add, mul_left_comm, mul_left_comm (Nat.card _)]
      refine congrArg _ <| h.card s M M' (act M (onG f)) (act M' (onG f')) B
        ⟨fun g hg => hg.2, hf.mod M, hf'.mod M', fun g x y => ?_, hB.left, hB.right⟩
      rw [act_apply, act_apply, h1, ← hB.smul, smul_assoc, smul_smul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
      simp
  obtain ⟨i, hi⟩ := hf.surj.hasRightInverse
  obtain ⟨i', hi'⟩ := hf'.surj.hasRightInverse
  refine ⟨D.map i, fun t j => i (u t j), fun t j => i' (u' t j), fun X _ π hπ => ?_⟩
  have hπ : s.Mod p π := hπ.mono ⟨le_rfl, fun _ h => h.1⟩
  exact ⟨hf.modelsOn P (fun _ _ => hi _) (fun _ _ => hi _) hπ,
    hf'.modelsOn P' (fun _ _ => (h2 _).trans (congrArg op (hi _))) (fun _ _ => hi' _) hπ⟩

theorem virtProP_inf_eps [TotallyDisconnectedSpace G] [H.Normal] (hH : QuotientIsVirtuallyProP p H) (hc : IsClosed (H : Set G))
    (hε : Continuous ε) : QuotientIsVirtuallyProP p (H ⊓ ε.ker) := by
  refine hH.inf ?_ hc (isClosed_singleton.preimage hε)
  have := virtProP_ker (A := ℤ_[p]) (r := (Units.coeHom _).comp ε) PadicInt.p_nonunit
    (IsCont.padic PadicInt.p_nonunit (.id _) (Units.continuous_val.comp hε))
  rwa [MonoidHom.ker_comp_of_injective _ _ Units.coeHom_injective] at this

variable {A R ι : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [CommRing R]
  [Algebra A R] [Fintype ι] [DecidableEq ι] {ρ ρ' : MatRep G ι R}

theorem lim_anti (hp : (p : A) ∈ maximalIdeal A) (hρ : ρ.Cont A) (hρ' : ρ'.Cont A) (φ : ℤ_[p] →+* A)
    (h : ∀ g, ρ' g = φ (ε g) • (ρ g⁻¹)ᵀ) (x : Stage H → MonoidAlgebra ℤ G) :
    ρ'.lim A (stages H) (fun s => anti ε s.k (x s)) = (ρ.lim A (stages H) x)ᵀ := by
  refine sub_eq_zero.1 (((hρ'.tends_lim hp _ _).sub
    ((hρ.tends_lim hp _ x).map (transposeLinearEquiv ι ι A R).toLinearMap)).unique ?_)
  obtain ⟨N, fg, m, -⟩ := hρ'.isCont
  refine ⟨N, fg, fun n => (Stage.eventually_ge { (default : Stage H) with k := n }).mono fun s hs => ?_⟩
  rw [sub_zero, ringJacobson_eq_maximalIdeal]
  let F := ρ'.alg.toAddMonoidHom.comp (anti ε s.k) - (transposeAddEquiv ι ι R).toAddMonoidHom.comp ρ.alg.toAddMonoidHom
  refine induction_on (motive := fun y => F y ∈ maximalIdeal A ^ n • N) (x s) (fun g => ?_)
    (fun a b ha hb => by rw [_root_.map_add]; exact add_mem ha hb) fun c a ha => by rw [map_zsmul]; exact zsmul_mem ha c
  have : F (.of ℤ G g) = φ ((epsMod ε s.k g).val - ε g) • ρ' g⁻¹ := by
    have o : ∀ (ρ : MatRep G ι R) g, ρ.alg (.of ℤ G g) = ρ g := fun ρ g => by simp [MatRep.alg]
    change ρ'.alg (anti ε s.k _) - (ρ.alg _)ᵀ = _
    rw [anti_of, map_nsmul, o, o, _root_.map_sub, _root_.map_natCast, sub_smul, Nat.cast_smul_eq_nsmul, sub_right_inj, h,
      smul_smul, ← _root_.map_mul]
    simp
  obtain ⟨c, hc⟩ : (p : ℤ_[p]) ^ s.k ∣ (epsMod ε s.k g).val - ε g := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, _root_.map_natCast]
    exact ZMod.natCast_zmod_val _
  rw [this, hc, _root_.map_mul, _root_.map_pow, _root_.map_natCast]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hs.1 (Ideal.pow_mem_pow hp _))) (m _)

theorem Counts.presents [Nonempty I] [TotallyDisconnectedSpace G] (h : Counts (MonoidHom.ker ρ ⊓ ε.ker) ε e e' a b)
    (hε : Continuous ε) (he : e.Bounded) (he' : e'.Bounded) (hp : (p : A) ∈ maximalIdeal A) (hρ : ρ.Cont A)
    (hρ' : ρ'.Cont A) (ht : ∀ (φ : ℤ_[p] →+* A) g, ρ' g = φ (ε g) • (ρ g⁻¹)ᵀ) (F : Families A R I ι) (F' : Families A R I' ι)
    (hF : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] b,
      e.Sol A (fun g => ρ.tensor M g) b ↔ b ∈ F M)
    (hF' : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] b,
      e'.Sol A (fun g => ρ'.tensor M g) b ↔ b ∈ F' M) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (u u' : _), Presents F D u ∧ Presents F' Dᵀ u' ∧
      n + a * Fintype.card ι = m + b * Fintype.card ι := by
  obtain ⟨φ⟩ := padicHom_nonempty hp
  obtain ⟨c, D, u, u', h1, h2⟩ := h.exists_model
    (virtProP_inf_eps (hρ.virtProP hp) (hρ.isCont.isClosed_eq (.const 1)) hε) hε inf_le_right
  have P := h1.presents he hρ hp inf_le_left hF
  have P' := h2.presents he' hρ' hp (fun g hg => by
    simp [ht φ, show ε g = 1 from hg.2, show ρ g⁻¹ = 1 from (MonoidHom.ker ρ).inv_mem hg.1]) hF'
  rw [show ρ'.limMat A (stages _) (fun s => (D s)ᵀ.map (anti ε s.k)) = (ρ.limMat A (stages _) D)ᵀ from
    Matrix.ext fun i j => congrFun₂ (lim_anti hp hρ hρ' φ (ht φ) fun s => D s j.1 i.1) i.2 j.2] at P'
  refine ⟨_, _, _, _, _, P.reindex (Fintype.equivFin _).symm (Fintype.equivFin _).symm,
    P'.reindex (Fintype.equivFin _).symm (Fintype.equivFin _).symm, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

end ArtinSoluble.Model
