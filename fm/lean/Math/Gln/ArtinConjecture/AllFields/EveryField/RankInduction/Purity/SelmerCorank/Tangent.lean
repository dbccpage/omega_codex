import Gln.ArtinConjecture.AllFields.GaloisPoints.Versality
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.Versality
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.Spread
open ArtinSoluble ArtinSoluble.CA Gal Function IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {B R R' ι σ : Type} [CommRing B] [IsCNL B] [CharP B p] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype σ] {S : F.Lev}

theorem homs_map {η : F.G → R} (h : η ∈ S.homs R) (f : R →+ R') : (fun g => f (η g)) ∈ S.homs R' :=
  ⟨fun _ _ => by simp only [h.1, map_add], fun g m => by simp only [h.2 g m, map_zero]⟩

variable (S) in
structure Add (η : F.G → B) : Prop where
  mem : η ∈ S.homs B
  cont : IsCont B η
  unr : ∀ g ∈ inertiaOff F.G S.set, η g = 0

theorem add_val {η} (h : η ∈ S.homs (ZMod p)) : Add S fun g => ((η g).val : B) := by
  obtain ⟨-, c, u⟩ := S.mem_homs_zmod.1 h
  refine ⟨?_, ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun _ x => ?_⟩, fun g ⟨w, a, b⟩ => by simp [u w a g b]⟩
  · simp only [ZMod.natCast_val]; exact homs_map h (ZMod.castHom dvd_rfl B).toAddMonoidHom
  exact (((IsLocallyConstant.iff_continuous _).2 c).eventually_eq x).mono fun y e => by simp only [e, sub_self, zero_mem]

theorem Add.thick {η : F.G → B} (h : Add S η) {ρ : MatRep F.G ι B} (r : ρ.IsRep B S.set) :
    (thick ρ η).IsRep B S.set ∧ ∀ (k : Type) [Field k] [Algebra B k], (thick ρ η).base k = thick (ρ.base k) fun g => algebraMap B k (η g) := by
  have e (g : F.G) : Gal.thick ρ η g = .fromBlocks (ρ g) (η g • ρ g) 0 (ρ g) := by rw [Gal.thick, dif_pos h.1.1]; rfl
  refine ⟨⟨r.1, ?_, fun g i => by simp [e, r.3 g i, h.unr g i]⟩, fun k _ _ => MonoidHom.ext fun g => ?_⟩
  · rintro (i | i) (j | j) <;> simp only [e]
    exacts [r.2 i j, h.cont.mul (r.2 i j), .const 0, r.2 i j]
  rw [MatRep.map_apply, e, Gal.thick, dif_pos fun a b => by rw [h.1.1, map_add]]
  ext (i | i) (j | j)
  exacts [rfl, (algebraMap B k).map_mul _ _, (algebraMap B k).map_zero, rfl]

variable (p B) in
include B in
theorem charP (k : Type) [Field k] [Algebra B k] : CharP k p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (algebraMap B k), CharP.cast_eq_zero, map_zero])

abbrev comb (η : σ → F.G → B) (k : Type) [Field k] [Algebra B k] : (σ → k) →ₗ[k] F.G → k := Fintype.linearCombination k fun i g => algebraMap B k (η i g)

theorem comb_apply {η : σ → F.G → B} {k : Type} [Field k] [Algebra B k] (c g) : comb η k c g = ∑ i, c i * algebraMap B k (η i g) := Finset.sum_apply _ _ _
theorem comb_mem {η : σ → F.G → B} (h : ∀ i, Add S (η i)) {k : Type} [Field k] [Algebra B k] (c) : comb η k c ∈ S.homs k :=
  Submodule.sum_smul_mem _ _ fun i _ => homs_map (h i).1 (algebraMap B k).toAddMonoidHom

variable (S B) in
theorem exists_span (Z : Set F.G) : ∃ (σ : Type) (_ : Fintype σ) (η : σ → F.G → B), (∀ i, Add S (η i)) ∧
    ∀ (k : Type) [Field k] [Algebra B k] ξ, ξ ∈ (comb η k).range ↔ ξ ∈ S.homs k ∧ ∀ g ∈ Z, ξ g = 0 := by
  classical
  obtain ⟨H, mH⟩ : ∃ H : Submodule (ZMod p) (F.G → ZMod p), ∀ η, η ∈ H ↔ η ∈ S.homs (ZMod p) ∧ ∀ g ∈ Z, η g = 0 :=
    ⟨S.homs (ZMod p) ⊓ .pi Z fun _ => ⊥, fun _ => .rfl⟩
  have : Finite H := .of_injective _ (Submodule.inclusion_injective (p' := S.homs (ZMod p)) fun η m => ((mH η).1 m).1)
  have := Fintype.ofFinite H
  have ad (a : H) := add_val (B := B) ((mH _).1 a.2).1
  have ex (a : H) : ∃ g, a.1 g = 0 → a = 0 := by by_contra! h; exact (h 1).2 (Subtype.ext (funext fun g => (h g).1))
  choose x hx using ex
  obtain ⟨L, hL⟩ := (LinearMap.funLeft (ZMod p) (ZMod p) x ∘ₗ H.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a e => hx a (congrFun e a))
  obtain ⟨b, hb⟩ : ∃ b : H → H, ∀ a : H, a = ∑ i, a.1 (x i) • b i := ⟨_, fun a => (LinearMap.congr_fun hL a).symm.trans (L.pi_apply_eq_sum_univ _)⟩
  refine ⟨H, this, fun i g => ((b i).1 g).val, fun i => ad _, fun k _ _ ξ => ⟨?_, fun ⟨h, z⟩ => ⟨fun i => ξ (x i), funext fun g => ?_⟩⟩⟩
  · rintro ⟨c, rfl⟩
    exact ⟨comb_mem (fun i => ad (b i)) c, fun g m => (comb_apply _ _).trans (Finset.sum_eq_zero fun i _ => by simp [((mH _).1 (b i).2).2 g m])⟩
  have := charP p B k
  let _ := ZMod.algebra k p
  rw [comb_apply, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
  intro l
  have := congrArg (fun a : H => a.1 g) (hb ⟨fun g => l (ξ g), (mH _).2 ⟨homs_map h l.toAddMonoidHom, fun g m => by simp [z g m]⟩⟩)
  simp only [map_natCast, ← nsmul_eq_mul', map_sub, map_sum, map_nsmul, sub_eq_zero]
  simpa [mul_comm] using this.symm

open TrivSqZeroExt in
variable (B σ) in
theorem exists_ring : ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A) (f : A →ₐ[B] B) (d : A →ₗ[B] σ → B) (e : Multiplicative (σ → B) →* A),
    IsCNL A ∧ IsLocalHom f.toRingHom ∧ (∀ x y, d (x * y) = f x • d y + f y • d x) ∧ (∀ x, f (e x) = 1) ∧ (∀ x, d (e x) = x.toAdd) ∧
      ∃ i : (σ → B) →ₗ[B] A, ∀ x, e (.ofAdd x) = 1 + i x := by
  have l : IsLocalHom (fstHom B B (σ → B)).toRingHom := ⟨fun _ => isUnit_iff_isUnit_fst.2⟩
  have := (fstHom B B (σ → B)).toRingHom.domain_isLocalRing
  exact ⟨TrivSqZeroExt B (σ → B), inferInstance, inferInstance, fstHom B B _, sndHom B _, ⟨⟨fun x => 1 + inr x.toAdd, by simp⟩, fun x y => by simp [mul_add, add_mul, add_assoc]⟩,
    isCNL_of_finite_of_isLocalRing (algebraMap B _) (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite B (B × (σ → B))))), l,
    fun x y => (snd_mul x y).trans (congrArg _ (op_smul_eq_smul _ _)), fun _ => add_zero _, fun _ => zero_add _, inrHom B _, fun _ => rfl⟩

theorem exists_der {A k : Type} [CommRing A] [Field k] [Algebra A k] (d : A →+ k) (h : ∀ x y, d (x * y) = x • d y + y • d x) : ∃ δ : Derivation ℤ A k, ∀ a, δ a = d a :=
  ⟨.mk' d.toIntLinearMap h, fun _ => rfl⟩

set_option maxHeartbeats 400000 in
theorem exists_tangent {ρ : MatRep F.G ι B} (hρ : ρ.IsRep B S.set) {η : σ → F.G → B} (hη : ∀ i, Add S (η i)) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) B) (X : σ → Matrix (Fin m) (Fin m) B), ∀ (k : Type) [Field k] [Algebra B k],
      selmerCorank B S (ρ.base k) = Mx.matrixNullity (M.map (algebraMap B k)) ∧
      ∀ c, selmerCorank B S (thick (ρ.base k) (comb η k c)) = Mx.matrixNullity (Mx.dbl (M.map (algebraMap B k)) (∑ i, c i • (X i).map (algebraMap B k))) := by
  obtain ⟨A, _, _, f, d, π, of, lf, hπ, mul, fπ, dπ⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (f : A →+* B) (d : A →+ σ → B) (π : MatRep F.G ι A),
      Surjective f ∧ IsLocalHom f ∧ π.IsRep A S.set ∧ (∀ x y, d (x * y) = f x • d y + f y • d x) ∧ (∀ g i j, f (π g i j) = ρ g i j) ∧ ∀ g i j, d (π g i j) = ρ g i j • (η · g) := by
    obtain ⟨A, _, _, f, d, e, _, lf, mul, fe, de, inr, ee⟩ := exists_ring B σ
    have : IsLocalHom (algebraMap B A) := ⟨fun a u => by simpa using u.map f⟩
    obtain ⟨χ, eχ⟩ : ∃ χ : F.G →* Aˣ, ∀ g, (χ g).1 = e (.ofAdd (η · g)) :=
      ⟨(e.comp (.mk' (fun g => .ofAdd (η · g)) fun a b => funext fun i => (hη i).1.1 a b)).toHomUnits, fun _ => rfl⟩
    have ap (g : F.G) (i j : ι) : (ρ.map (algebraMap B A)).twist χ g i j = ρ g i j • e (.ofAdd (η · g)) := by rw [Algebra.smul_def, mul_comm, ← eχ]; rfl
    refine ⟨A, inferInstance, inferInstance, f.toRingHom, d.toAddMonoidHom, (ρ.map (algebraMap B A)).twist χ, fun b => ⟨_, f.commutes b⟩, lf, (hρ.localHom (algebraMap B A)).twist (χ := χ) ?_ fun g m => Units.ext ?_, mul,
      fun g i j => by rw [ap]; simp [fe], fun g i j => by rw [ap]; simp [de]⟩
    · simp only [eχ, ee]
      exact ((IsCont.const _).add ((IsCont.pi fun i => (hη i).cont).map inr)).extend (IsCont.jacobson_le (algebraMap B A))
    · simp only [eχ, (hη _).unr g m]; exact e.map_one
  obtain ⟨m, M, u, -, P, -⟩ := hπ.exists_square (IsBalanced.xi F.le S.isLevel)
  refine ⟨m, M.map f, fun i => M.map (d · i), fun k _ _ => ?_⟩
  have := charP p B k
  let _ := f.toAlgebra
  let _ := ((algebraMap B k).comp f).toAlgebra
  have : IsLocalHom (algebraMap A B) := lf
  have : IsScalarTower A B k := .of_algebraMap_eq' rfl
  have al (a : A) : algebraMap A k a = algebraMap B k (f a) := rfl
  have r : (π.base k).IsRep A S.set := ⟨hπ.1, fun i j => (hπ.2 i j).algebraMap k, fun g m => by simp [hπ.unr g m]⟩
  rw [show ρ.base k = π.base k from MonoidHom.ext fun g => Matrix.ext fun i j => congrArg (algebraMap B k) (fπ g i j).symm]
  rw [show (M.map f).map (algebraMap B k) = M.map (algebraMap A k) from rfl, ArtinAllFieldsProofs.YVersal2.selmerCorank_extend r B]
  refine ⟨((Mx.presAll P k).finrank :), fun c => ?_⟩
  obtain ⟨δ, eδ⟩ : ∃ δ : Derivation ℤ A k, ∀ a, δ a = ∑ i, d a i • c i :=
    exists_der ((Fintype.linearCombination B c).toAddMonoidHom.comp d) fun x y => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, mul, map_add, map_smul]; simp only [Algebra.smul_def, al]
  have t : Mx.Twists π δ (comb η k c) := fun g i j => by
    rw [eδ, dπ, comb_apply, al, fπ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]; ring
  have bd : Mx.Bdd δ := ⟨_, Submodule.fg_span (Set.finite_range c), fun a => by
    rw [eδ]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨x, e⟩ := of (d a i)
    rw [← e, Algebra.smul_def, ← al, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  rw [ArtinAllFieldsProofs.YVersal2.selmerCorank_extend (VersalityProof.thick_rep (comb_mem hη c) r) B, t.selmerCorank (comb_mem hη c).1 bd (Mx.presAll P)]
  refine congrArg (fun X => Mx.matrixNullity (Mx.dbl (M.map (algebraMap A k)) X)) ?_
  ext i j
  rw [Matrix.sum_apply]
  exact (eδ _).trans (Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).trans (mul_comm _ _))

end ArtinAllFields.EF.RankInduction₂.Purity₃.Spread
