import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.GroupRingLocalization
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.SmithTheorem
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {R R' A : Type} [CommRing R] [CommRing R'] [CommGroup A] {r : R →+* R'} {𝒞 : Type*} [Category* 𝒞] {χ : A →* R'}

theorem isCo_tw {S M : Type} [MulAction A S] [AddCommGroup M] [Module R M] (b : Module.Basis S R M) (T : A → M →ₗ[R] M)
    (hb : ∀ a s, T a (b s) = b (a • s)) (π : M →ₛₗ[r] Tr.TwistedCoefficientModule χ S) (h : ∀ s, π (b s) = Tr.TwistedCoefficientModule.of χ s) : IsCo (fun a x => T a x) χ π := by
  refine ⟨fun a => LinearMap.congr_fun (f := π.comp (T a)) (g := χ a • π) (b.ext (by simp [hb, h, Tr.TwistedCoefficientModule.of_smul])), ?_, fun N _ _ g hg => ?_⟩
  · rw [← Submodule.ker_mkQ (Submodule.span R' (Set.range π)), LinearMap.ker_eq_top]
    exact Tr.TwistedCoefficientModule.hom_ext χ fun s => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, h s⟩)
  · let l := Tr.TwistedCoefficientModule.lift χ (fun s => g (b s)) (by simp [← hb, hg])
    exact ⟨l, LinearMap.congr_fun (f := l.comp π) (g := g) (b.ext (by simp [l, h]))⟩

variable {F : 𝒞 ⥤ ModuleChainComplex R} {G : 𝒞 ⥤ ModuleChainComplex R'} {T : A →* End F} {X Y : 𝒞}

def PermAt (T : A →* End F) (X : 𝒞) : Prop :=
  ∀ n, ∃ (S : Type) (_ : MulAction A S) (b : Module.Basis S R ((F.obj X).X n)), ∀ a s, ((T a).app X).f n (b s) = b (a • s)

theorem PermAt.free (h : PermAt T X) (hχ : Tr.Faithful χ) {n : ℕ} {N : ModuleCat.{0} R'} {π : (F.obj X).X n →ₛₗ[r] N}
    (c : IsCo (fun a x => ((T a).app X).f n x) χ π) : Module.Free R' N := by
  obtain ⟨S, _, b, hb⟩ := h n
  have := hχ.free S
  obtain ⟨ρ, h, -⟩ := (isCo_tw b (fun a => (((T a).app X).f n).hom) hb
    (((Tr.twRel χ S).mkQ.comp (Finsupp.mapRange.linearMap r.toSemilinearMap)).comp b.repr.toLinearMap)
    (by simp [Tr.TwistedCoefficientModule.of])).factor (s := .id R') c (fun _ => rfl) fun _ => rfl
  exact .of_equiv (.ofBijective ρ h.bijective)

theorem Coinv.exists_loc {P : Type} [CommRing P] {i : R →+* P} {ω : A →* P} {L : 𝒞 ⥤ ModuleChainComplex P} (π : Coinv r F G T χ) (ι : Coinv i F L T ω)
    (hχ : Tr.Faithful χ) (φ : P →+* R') (h₁ : ∀ x, φ (i x) = r x) (h₂ : ∀ a, φ (ω a) = χ a) :
    ∃ (L' : 𝒞 ⥤ ModuleChainComplex (_root_.Localization ((IsUnit.submonoid R').comap φ))) (l : ComplexFunctorBaseChange (algebraMap _ _) L L') (ψ : _) (ρ : ComplexFunctorBaseChange ψ L' G),
      (∀ x, ψ (algebraMap _ _ x) = φ x) ∧ (∀ X n, IsLoc ((IsUnit.submonoid R').comap φ) ((l.app X).hmg n)) ∧
      (∀ X, PermAt T X → ∀ n, Module.Free (_root_.Localization ((IsUnit.submonoid R').comap φ)) ((L'.obj X).X n)) ∧
      ∀ X n x, (ρ.app X).f n ((l.app X).f n ((ι.app X).f n x)) = (π.app X).f n x := by
  let S := (IsUnit.submonoid R').comap φ
  obtain ⟨L', l, hl⟩ := Twist.exists_loc L S
  obtain ⟨σ, hσ⟩ := ι.factor π φ h₁ h₂
  obtain ⟨ψ, hψ⟩ : ∃ ψ : _root_.Localization S →+* R', ∀ x, ψ (algebraMap _ _ x) = φ x :=
    ⟨IsLocalization.lift (M := S) (g := φ) fun s => s.2, IsLocalization.lift_eq _⟩
  obtain ⟨ρ, hρ⟩ := l.uni.factor σ.uni ψ hψ fun a => a.elim
  refine ⟨L', l, ψ, ρ, hψ, hl, fun X h n => ?_, fun X n x => (hρ X n _).trans (hσ X n x)⟩
  refine h.free (χ := (algebraMap P (_root_.Localization S)).toMonoidHom.comp ω) (fun a ha => ?_)
    ((ι.isCo X n).isCoinvariants_comp_baseChange (t := (algebraMap _ _).comp i) (l.isBC X n) (fun _ => rfl) fun _ => rfl)
  simpa using IsLocalization.map_units (_root_.Localization S) (⟨ω a - 1, show IsUnit (φ _) by simpa [h₂] using hχ a ha⟩ : S)

theorem exists_ringHom (r : R →+* R') (χ : A →* R') :
    ∃ φ : MonoidAlgebra R A →+* R', (∀ x, φ (algebraMap _ _ x) = r x) ∧ ∀ a, φ (MonoidAlgebra.of R A a) = χ a :=
  letI := r.toAlgebra
  ⟨MonoidAlgebra.lift R R' A χ, (MonoidAlgebra.lift R R' A χ).commutes, MonoidAlgebra.lift_of χ⟩

theorem Coinv.quasiIso (π : Coinv r F G T χ) (hχ : Tr.Faithful χ) (hX : PermAt T X) (hY : PermAt T Y) (f : X ⟶ Y)
    (h : QuasiIso (F.map f)) : QuasiIso (G.map f) := by
  obtain ⟨L, ι, hι⟩ := exists_groupRing F T
  obtain ⟨φ, h₁, h₂⟩ := exists_ringHom r χ
  obtain ⟨L', l, ψ, ρ, -, hl, fr, -⟩ := π.exists_loc ι hχ φ h₁ h₂
  refine ρ.quasiIso f (fr X hX) (fr Y hY) (l.uni.quasiIso_of_isLoc (fun s hs => IsLocalization.map_units _ ⟨s, hs⟩) hl f ?_)
  refine ι.quasiIso_of_isLoc (S := ⊥) (fun s hs => by rw [Submonoid.mem_bot.1 hs, map_one]; exact isUnit_one) (fun X n => ?_) f h
  have b := (ι.app X).semilinear_quasiIso_of_bijective (hι X) n
  exact ⟨fun y => ⟨1, rfl, b.2 _⟩, fun x e => ⟨1, rfl, b.1 (by rw [one_smul, e, map_zero])⟩⟩

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]

theorem exists_addHom {V : Type} [AddCommGroup V] [Module (ZMod p) V] (v : κˣ → V) (h : ∀ a b c : κˣ, (a + b : κ) = c → v a + v b = v c) :
    ∃ θ : κ →+ V, ∀ a : κˣ, θ a = v a := by
  classical
  obtain ⟨θ, h0, h1⟩ : ∃ θ : κ → V, θ 0 = 0 ∧ ∀ a : κˣ, θ a = v a := ⟨fun x => if h : x = 0 then 0 else v (.mk0 x h), by simp⟩
  have add (x y : κ) (e : x + y ≠ 0) : θ (x + y) = θ x + θ y := by
    by_cases hx : x = 0
    · simp [hx, h0]
    by_cases hy : y = 0
    · simp [hy, h0]
    simpa [← h1] using (h (.mk0 x hx) (.mk0 y hy) (.mk0 _ e) rfl).symm
  refine ⟨.mk' θ fun x y => ?_, h1⟩
  by_cases hy : y = 0
  · simp [hy, h0]
  refine (ne_or_eq (x + y) 0).elim (add x y) fun e => ?_
  have mul (k : ℕ) (hk : k < p) : θ (k * y) = (k : ZMod p) • θ y := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have := mul_ne_zero ((CharP.cast_eq_zero_iff κ p (k + 1)).not.2 (Nat.not_dvd_of_pos_of_lt k.succ_pos hk)) hy
      rw [Nat.cast_succ, add_one_mul] at this ⊢
      rw [add _ _ this, ih (by omega), Nat.cast_succ, add_smul, one_smul]
  have : θ (-y) = -θ y := by simpa [Nat.cast_sub hp.out.one_le] using mul (p - 1) (Nat.sub_one_lt hp.out.ne_zero)
  rw [e, h0, eq_neg_of_add_eq_zero_left e, this, neg_add_cancel]

variable [PerfectRing κ p]

variable (p κ) in
theorem bijective_pow : Function.Bijective fun x : MonoidAlgebra (ZMod p) κˣ => x ^ p := by
  have : CharP (MonoidAlgebra (ZMod p) κˣ) p := charP_of_injective_algebraMap' (ZMod p) p
  convert (MonoidAlgebra.domCongr (ZMod p) (ZMod p) (Units.mapEquiv (frobeniusEquiv κ p).toMulEquiv)).bijective with x
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_pow hp.out.ne_zero]
  | add x y hx hy => rw [add_pow_char, hx, hy, map_add]
  | single a c => rw [MonoidAlgebra.single_pow, ZMod.pow_card, MonoidAlgebra.domCongr_single]; rfl

theorem Coinv.qi {r : ZMod p →+* κ} {F : 𝒞 ⥤ ModuleChainComplex (ZMod p)} {G : 𝒞 ⥤ ModuleChainComplex κ} {T : κˣ →* End F} (π : Coinv r F G T (Units.coeHom κ))
    (hX : PermAt T X) (h : ∀ n (a b c : κˣ), (a + b : κ) = c →
      homologyMap ((T a).app X) n + homologyMap ((T b).app X) n = homologyMap ((T c).app X) n) : (π.app X).IsSemilinearQuasiIso := by
  obtain ⟨L, ι, hι⟩ := exists_groupRing F T
  obtain ⟨φ, h₁, h₂⟩ := exists_ringHom r (Units.coeHom κ)
  obtain ⟨L', l, ψ, ρ, hψ, hl, fr, e⟩ := π.exists_loc ι (fun a ha => by simpa [sub_eq_zero] using ha) φ h₁ h₂
  have q := (ι.app X).semilinear_quasiIso_of_bijective (hι X)
  have : IsReduced (MonoidAlgebra (ZMod p) κˣ) :=
    (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun x e => (bijective_pow p κ).1 (e.trans (zero_pow hp.out.ne_zero).symm)
  obtain ⟨q₁, q₂⟩ := SMap.of_perfect_loc (p := p) hψ (l.app X) (hl X) (ρ.app X) (ρ.isBC X) (fr X hX)
    (fun x => (eq_or_ne x 0).elim (fun e => ⟨0, by simp [e]⟩) fun e => ⟨_, h₂ (.mk0 x e)⟩)
    (by rw [← map_natCast (algebraMap (ZMod p) _), ZMod.natCast_self, map_zero]) (bijective_pow p κ).2 fun n k a ha => by
      obtain ⟨k, rfl⟩ := (q n).2 k
      obtain ⟨θ, hθ⟩ := exists_addHom (p := p) (fun a => homologyMap ((T a).app X) n k) fun a b c e => ConcreteCategory.congr_hom (h n a b c e) k
      suffices a • (ι.app X).hmg n k = (ι.app X).hmg n (θ (φ a)) by rw [this, ha, map_zero, map_zero]
      refine a.induction_on (motive := fun a => a • (ι.app X).hmg n k = (ι.app X).hmg n (θ (φ a))) (fun a => ?_) (fun a b ha hb => ?_) fun c a ha => ?_
      · rw [h₂, Units.coeHom_apply, hθ]; exact (ι.semilinear_homology_action a n k).symm
      · rw [add_smul, ha, hb, map_add, map_add, map_add]
      · rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, smul_assoc, ha, map_nsmul, map_nsmul, map_nsmul]
  intro n
  convert (q₂ n).comp ((q₁ n).comp (q n)) using 1
  exact funext fun k => (Cls.of_class k).elim fun x a => ((π.app X).cls a).unique (SMap.cls _ (SMap.cls _ (SMap.cls _ a))) (e X n x).symm

end ArtinAllFields.GammaSpaceModel.Twist
