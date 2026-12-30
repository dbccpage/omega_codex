import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.FiveComplexes
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
open scoped CategoryTheory ArtinAllFields.CyclicPatchedModules
open CyclicPatchedModules (mat Cap capDeg ParameterIdeal spanPSupIU)
variable {p n q r : ℕ} [Fact p.Prime] {K A R R' : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R'] [Algebra ℤ_[p] R'] {X : Side p K} {S T : Set (Pl K)} {la : (Af K)ˣ → A}
  {N : ℕ} {χ : (Af K)ˣ →* Aˣ} {𝓘 : Types}

def IsTwist (X : Side p K) (χ : (Af K)ˣ →* Aˣ) {Ψ Ψ' : OrdinaryCoefficientSystem N K A A} (dg : IsDifferentialGraded A Ψ.Ch) (a : Red Ψ'.Ch ⊥ (.id A) dg.cx) : Prop :=
  ∀ (f : Module.End A Ψ.Ch) (f' : Ψ'.Ch → Ψ'.Ch), IsHom 0 f →
    (∀ x, f' (Ψ.map Ψ' id (X.twist fun x => (χ x : A)) x) = Ψ.map Ψ' id (X.twist fun x => (χ x : A)) (f x)) → Rep a a 0 (mat (dg.toHom dg f)) f'

theorem exists_twist (κ : X.KroneckerData A) (pos : N ≠ 0) {δ δ' : Fin N → (Af K)ˣ →* Aˣ} (h : IsChar p S δ) (cl : IsClassFn S χ) (e : ∀ i x, δ i x = δ' i x * χ x)
    {Ψ Ψ' : OrdinaryCoefficientSystem N K A A} (dg : IsDifferentialGraded A Ψ.Ch) (e₁ : Ψ = X.ord S δ (X.allow S 𝓘) A) (e₂ : Ψ' = X.ord S δ' (X.allow S 𝓘) A) :
    ∃ a : Red Ψ'.Ch ⊥ (.id A) dg.cx, IsTwist X χ dg a ∧ Twisted S κ χ (.ofSys κ dg) a := by
  have : NeZero N := ⟨pos⟩
  have su : X.IsSupp S (X.allow S 𝓘) := X.isSupp_allow h.lev
  have tw {δ δ' : Fin N → (Af K)ˣ →* Aˣ} {χ : (Af K)ˣ →* Aˣ} (cl : IsClassFn S χ) (e : ∀ i x, δ i x = δ' i x * χ x) :
      (X.ord S δ (X.allow S 𝓘) A).IsMap (X.ord S δ' (X.allow S 𝓘) A) id id (X.twist fun x => (χ x : A)) := by
    obtain rfl : δ = (δ' · * χ) := funext fun i => MonoidHom.ext (e i)
    exact X.isMap_twist cl
  have m := tw cl e
  have m' := tw (δ := δ') (δ' := δ) (χ := χ⁻¹) (cls_map cl (·⁻¹)) (by simp [e])
  rw [← e₁, ← e₂] at m m'
  have o : Ord X S Ψ := by rw [e₁]; exact ⟨this, h.lev, h.nil, .sys _ _ su⟩
  have o' : Ord X S Ψ' := by rw [e₂]; exact ⟨this, h.lev, h.nil, .sys _ _ su⟩
  have : Module.Projective A Ψ.Ch := by rw [e₁]; exact X.valid_sys.projective fun s _ => have := (X.free_stalk h su su s).1; .of_free
  have inv {Ψ Ψ' : OrdinaryCoefficientSystem N K A A} {f g} (m : Ψ.IsMap Ψ' id id f) (m' : Ψ'.IsMap Ψ id id g) (e : ∀ x a, g (f x) a = x a) (x) : Ψ'.map Ψ id g (Ψ.map Ψ' id f x) = x := by
    induction x using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | of s ne x a => rw [m.map_of a, m'.map_of (m.sub s ne x a), funext (e x), List.map_id, List.map_id]
  have l := inv m m' (by simp [Side.twist])
  have r := inv m' m (by simp [Side.twist])
  obtain ⟨a, k⟩ := exists_self dg
  obtain ⟨a', ov⟩ := a.exists_over (𝔟 := ⊥) (m.isHom o.valid o'.valid) ⟨fun x => ⟨_, r x⟩, fun x z => by rw [← l x, z, map_zero]; exact zero_mem _⟩ o'.dg Submodule.fg_bot
  refine ⟨a', fun f _ hf => (k f hf).push ov ov, cl, fun lev le c => (k _ ((o.mono lev le).hom κ c)).push ov ov ?_, fun hv i => (k _ (o.hom_hecke hv i)).push ov ov fun x => ?_⟩
  · exact LinearMap.congr_fun (Side.zeta_twist ((o.mono lev le).std κ c) (o'.mono lev le).ord (o.mono lev le).ord (χ := (Units.coeHom A).comp χ) (cls_map (cls_mono cl le) Units.val) m)
  · induction x using Sys.Ch.ind' with
    | zero => simp only [map_zero, smul_zero]
    | add _ _ a b => simp only [map_add, smul_add, a, b]
    | of s ne f a =>
      have t := o.isMap_hecke hv i
      have t' := o'.isMap_hecke hv i
      simp only [hecke]
      rw [m.map_of a, t.map_of a, t'.map_of (m.sub s ne f a), m.map_of (t.sub s ne f a), X.twist_heckeP h.lev hv cl,
        (Ψ'.isCo_of.lin _).smul _ _ (t'.sub _ (by simpa) _ (m.sub s ne f a)), RingHom.id_apply]

def chr (φ : A →+* R) (χ : (Af K)ˣ →* Aˣ) : (Af K)ˣ →* Rˣ := (Units.map (φ : A →* R)).comp χ
theorem chr_val (φ : A →+* R) (x) : (chr φ χ x : R) = φ (χ x) := rfl

variable (X S 𝓘) in
abbrev psHyp (γ : Fin n → (Af K)ˣ →* Rˣ) : Hyp n R X S := ⟨R, X.principalSeriesAt R S fun i => eps p .univ R * γ i, 𝓘⟩

variable {γ : Fin n → (Af K)ˣ →* Aˣ} {φ : A →+* R}

theorem isChar_eps (X : Side p K) (h : IsChar p S γ) : IsChar p S fun i => eps p .univ A * γ i :=
  ⟨h.lev, h.nil, fun i => ((cls_eps X h.lev h.nil).smooth.comp_continuous (Lc.continuous_part S)).mul (h.smooth i)⟩

theorem quo_ps (h : IsChar p S γ) (ok : (psHyp X S 𝓘 γ).Ok χ) (su : Function.Surjective φ) (e : ∀ x, φ (χ (part S x)) = 1) :
    Quo (psHyp X S 𝓘 γ) (psHyp X S 𝓘 fun i => chr φ (γ i)) χ 1 φ.toSemilinearMap := by
  have k (i x) : ((eps (K := K) p .univ R * chr φ (γ i)) (part S x) : R) = φ ((eps (K := K) p .univ A * γ i) (part S x)) := by
    simp only [MonoidHom.mul_apply, Units.val_mul, map_mul, chr_val, eps_map h.nil]
  exact Hom.quo ⟨ok, ⟨⟨h.lev, nil_map h.nil φ, fun _ => IsLocallyConstant.const 1⟩, ok.pos, ok.proper, .inl ⟨_, rfl⟩⟩, rfl, comp_mem_flagged h.nil k, fun x => (e x).symm⟩
    ⟨_, _, isChar_eps X h, k, rfl, rfl⟩ ⟨su, fun x z => (Ideal.mul_top (RingHom.ker φ)).ge z⟩

theorem cls_unit (cl : IsClassFn S χ) {u} (h : IsSUnit S (princ u)) : χ (part S (princ u)) = 1 := by
  rw [← cl.unram _ _ h, part_mul_compl, ← one_mul (princ u), cl.princ, map_one]

theorem exists_coact [NeZero q] {δ : Fin (n + 1) → (Af K)ˣ →* Aˣ} {τ : Chr q K} (cl : IsClassFn S χ) {Δ : A →+* Cyc R q} (au : ∀ x, Cyc.aug R q (Δ x) = φ x)
    (va : ∀ i x, Δ (δ i (part S x) * χ (part S x)) = .single (if i = .last n then τ (part S x) else 1) (φ (δ i (part S x) * χ (part S x))))
    {H : Hyp n A X S} {H' : Hyp n R X S} {w : H.W →ₛₗ[φ] H'.W} (h : Hom H H' (δ (.last n)) 1 w) (k : Hom (H'.ext q) H' (univ R τ) 1 (H'.augmentationCoefficientMap q))
    (e : H.π = X.principalSeriesAt H.W S fun i => eps p .univ A * δ i.castSucc) (e' : H'.π = X.principalSeriesAt H'.W S fun i => eps p .univ R * chr φ (δ i.castSucc))
    (v : H.W →ₛₗ[Δ] (H'.ext q).W) (ev : ∀ x, H'.augmentationCoefficientMap q (v x) = w x) (B) :
    ∃ F : (H.high (δ (.last n)) B).Ch →ₛₗ[Δ] ((H'.ext q).high (univ R τ) B).Ch, IsHom 0 F ∧ ∀ x, H'.red τ B (F x) = change w _ _ x := by
  let ι := (algebraMap R (Cyc R q)).comp φ
  obtain ⟨ξ, cξ, vξ⟩ : ∃ ξ : (Af K)ˣ →* (Cyc R q)ˣ, IsClassFn S ξ ∧ ∀ x, (ξ x).val = ι (χ x) * Δ (χ x⁻¹) :=
    ⟨chr ι χ / chr Δ χ, cls_map cl fun a => Units.map (ι : A →* Cyc R q) a / Units.map (Δ : A →* Cyc R q) a, div_val _ _⟩
  let θ : Fin (n + 1) → (Af K)ˣ →* (Cyc R q)ˣ := Fin.snoc (fun i => chr ι (δ i.castSucc)) (univ R τ)
  have c : IsChange v (H.high (δ (.last n)) B) (X.ord S (θ · * ξ) (X.allow S (step n H.𝓘 B)) (H'.ext q).W) := by
    refine change_sys ?_
    rw [e, ← BorelIwasawa.principalSeries_succ_eq_ind]
    refine comp_mem_flagged h.src.nil fun i x => ?_
    have : (θ i (part S x)).val * ι (χ (part S x)) = Δ (δ i (part S x) * χ (part S x)) := by
      rw [va]; cases i using Fin.lastCases <;> simp [θ, ι, univ, chr_val, ← h.chr]
    rw [MonoidHom.mul_apply, Units.val_mul, vξ, ← mul_assoc, this, ← map_mul, mul_assoc, inv_val, mul_one]
  have eq : X.ord S θ (X.allow S (step n H.𝓘 B)) (H'.ext q).W = (H'.ext q).high (univ R τ) B := by
    have : (H'.ext q).π = X.principalSeriesAt (H'.ext q).W S fun i => eps p .univ _ * θ i.castSucc := by
      refine (ext_pi_eq_flagged_of_eq_flagged h.tgt.nil e').trans (congrArg _ (funext fun i => MonoidHom.ext fun x => Units.ext ((chr_val (algebraMap R (Cyc R q)) x).trans ?_)))
      simp only [θ, ι, Fin.snoc_castSucc, MonoidHom.mul_apply, Units.val_mul, map_mul, chr_val, eps_map h.tgt.nil, RingHom.comp_apply]
    rw [Side.ord, Side.ps, BorelIwasawa.principalSeries_succ_eq_ind, ← this, ← h.types, show θ (.last n) = univ R τ by simp [θ]]; rfl
  have m := X.isMap_twist (δ := θ) (A := X.allow S (step n H.𝓘 B)) (W := (H'.ext q).W) cξ
  rw [eq] at m
  refine ⟨(Sys.map (X.ord S (θ · * ξ) (X.allow S (step n H.𝓘 B)) (H'.ext q).W) _ id (X.twist fun x => (ξ x).val)).comp (change v _ _),
    (m.isHom X.valid_sys X.valid_sys).comp (c.isHom X.valid_sys X.valid_sys), fun x => ?_⟩
  induction x using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | of s ne f a =>
    rw [LinearMap.comp_apply, c.of a, m.map_of (c.sub s f a), Hyp.red, (k.high B).of (m.sub s ne _ (c.sub s f a)), (h.high B).of a, List.map_id]
    have (x : (Af K)ˣ) : (Cyc.aug R q).toRingHom (ξ x) = 1 := by
      change Cyc.aug R q _ = 1
      rw [vξ, map_mul, au, RingHom.comp_apply, AlgHom.commutes, Algebra.algebraMap_self_apply, ← map_mul, inv_val, map_one]
    simp only [Function.comp_def, Side.twist, map_smulₛₗ, ev, this, one_smul]

end ArtinAllFields.Zeta.FrameConstruction
