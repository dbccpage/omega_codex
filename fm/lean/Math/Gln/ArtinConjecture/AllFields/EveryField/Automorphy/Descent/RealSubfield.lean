import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CountDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
open ArtinSoluble ArtinSoluble.L NumberField
open LimitField (ofField)
variable {p : ℕ} [hp : Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] {P : LimitField p} {g g₀ : 𝔾 p} {𝒦 𝒦' : PField p}

theorem le_of_isGaloisTower (h : IsGaloisTower₂ 𝒦 𝒦') : 𝒦 ≤ 𝒦' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

omit hp in
theorem steps_le {T T' F} (h : Steps T T' P F) : F ≤ P := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans h.galois.le ih

section
variable (B : ArtinSoluble.L.Base p)
theorem mem_fld {s} : s ∈ (B.fld P g).fixingSubgroup ↔ B.dec g s ∈ P := SetLike.ext_iff.1 (B.fixingSubgroup_fld P g) s
theorem eps_dec (g s) : eps p (B.dec g s) = epsL s := B.eps_dec
theorem dec_mul (g a s) : B.dec (g * a) s = a⁻¹ * B.dec g s * a := by simp only [Base.dec_apply]; group

theorem exists_global (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (g : 𝔾 p) :
    ∃ U : LimitField p, IsFixedField U.toSubgroup ∧ ∀ s, B.dec g s ∈ U ↔ s ∈ 𝒦.fixingSubgroup := by
  let f := (toAbsoluteGalois p).comp (B.dec g)
  obtain ⟨_, -, -, b, -⟩ := Place.IsFixed.exists_qPlace (w := B.place g) ⟨p, B.place_mem g⟩
  have inj : Function.Injective f := fun s t e => B.dec_injective g (b.injOn (B.mem_D.2 ⟨s, rfl⟩) (B.mem_D.2 ⟨t, rfl⟩) e)
  obtain ⟨W, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (𝒦.fixingSubgroup_isOpen.isClosed_compl.isCompact.image (map_continuous f)).isClosed.isOpen_compl
    fun ⟨s, m, e⟩ => m (inj (e.trans (map_one f).symm) ▸ 𝒦.fixingSubgroup.one_mem)
  let V := 𝒦.fixingSubgroup.map f.toMonoidHom ⊔ W.toSubgroup
  refine ⟨.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous ⟨V, Subgroup.isOpen_mono le_sup_right W.isOpen⟩,
    fun g e => show toAbsoluteGalois p g ∈ V from e ▸ one_mem _, fun s => show f s ∈ V ↔ _ from ⟨fun m => ?_, fun m => Subgroup.mem_sup_left ⟨s, m, rfl⟩⟩⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, x, hx, e⟩ := Subgroup.mem_sup_of_normal_right.1 m
  refine (mul_mem_cancel_left (𝒦.fixingSubgroup.inv_mem ht)).1 (by_contra fun no => h hx ⟨_, no, ?_⟩)
  rw [map_mul, map_inv, ← e]; exact inv_mul_cancel_left ..

theorem exists_local (pl : Plain 𝒦) (n : ℕ) (nP : P.toSubgroup.Normal) (un : ∀ w ∈ pPlaces p, w.I ≤ P.toSubgroup) :
    ∃ 𝒦', IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ n ≤ Module.finrank ℚ_[p] 𝒦' ∧ ∀ s ∈ 𝒦'.fixingSubgroup, ∀ g, B.dec g s ∈ P := by
  have := pl.fd
  obtain ⟨d, dI, φ, dφ⟩ : ∃ d : PadicAbsoluteGaloisGroup₂ p →ₜ* Multiplicative ℤ_[p], (∀ s, HasDeg s 0 → d s = 1) ∧ ∃ φ, d φ = .ofAdd 1 := by
    obtain ⟨f, fI, fφ⟩ := (B.place 1).exists_unramChar ⊤
    obtain ⟨φ, h⟩ := (B.place 1).exists_isFrob ⊤
    obtain ⟨φ, rfl⟩ := B.mem_D.1 h.mem_D
    exact ⟨f.comp ⟨(B.dec 1).toMonoidHom.codRestrict _ fun s => ⟨B.mem_D.2 ⟨s, rfl⟩, trivial⟩, (B.dec 1).continuous.subtype_mk _⟩,
      fun s m => fI _ (B.dec_mem_I.2 m), φ, fφ _ h⟩
  let A : Subgroup (Multiplicative ℤ_[p]) := ⟨⟨⟨{x | (p : ℤ_[p]) ^ n ∣ x.toAdd}, fun a b => dvd_add a b⟩, dvd_zero _⟩, fun a => dvd_neg.2 a⟩
  let W := A.comap d.toMonoidHom ⊓ P.toSubgroup.comap B.dec₀.toMonoidHom
  have nW : W.Normal := Subgroup.normal_inf_normal ..
  have o : IsOpen ((𝒦.fixingSubgroup ⊓ W : Subgroup (PadicAbsoluteGaloisGroup₂ p)) : Set (PadicAbsoluteGaloisGroup₂ p)) :=
    𝒦.fixingSubgroup_isOpen.inter (((isOpen_dvd n).preimage (continuous_toAdd.comp d.continuous)).inter (P.isOpen.preimage B.dec₀.continuous))
  obtain ⟨L, e⟩ : ∃ L : PField p, L.fixingSubgroup = 𝒦.fixingSubgroup ⊓ W :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o⟩⟩
  have fd : FiniteDimensional ℚ_[p] L := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact o)
  have mem {x} (h : ∀ s ∈ 𝒦.fixingSubgroup ⊓ W, s x = x) : x ∈ L := (InfiniteGalois.fixedField_fixingSubgroup L).le fun s => h s (e.le s.2)
  refine ⟨L, .single ⟨fun x m => mem fun s h => h.1 ⟨x, m⟩, fun t ht x m => mem fun s h => ?_⟩,
    ⟨fd, fun s m => pl.mu s (e.le m).1, pl.ex.imp fun s h => ⟨e.ge ⟨h.1, show d s ∈ A by rw [dI s h.2.1]; exact one_mem _, ?_⟩, h.2⟩⟩, ?_,
    fun s m g => nP.conj_mem' _ (e.le m).2.2 g⟩
  · have : (t⁻¹ * s * t) x = x := e.ge (Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem ht) h.1) ht, nW.conj_mem' s h.2 t⟩) ⟨x, m⟩
    simpa using congrArg t this
  · simpa using un _ (B.place_mem 1) (B.dec_mem_I.2 h.2.1)
  · have i := L.finrank_eq_fixingSubgroup_index
    obtain ⟨j, j0, le, m⟩ := L.fixingSubgroup.exists_pow_mem_of_index_ne_zero (i ▸ Module.finrank_pos.ne') φ
    have c : (p : ℤ_[p]) ^ n ∣ (d (φ ^ j)).toAdd := (e.le m).2.1
    have : p ^ n ≤ j := Nat.le_of_dvd j0 (mod_cast (PadicInt.pow_p_dvd_int_iff (p := p) n j).1 (by simpa [dφ] using c))
    have := n.lt_pow_self hp.1.one_lt
    omega
end

theorem mul_complexConjugation_mem_iff_notMem (C : Const p) : g * complexConjugation p ∈ C.B.LimitFieldOfE ↔ g ∉ C.B.LimitFieldOfE :=
  (Subgroup.mul_mem_iff_of_index_two C.B.index_EL_eq_two).trans (iff_false_right (by simpa [C.E_eq] using C.E.complex 1))
theorem c_E₀ (C : Const p) : g * complexConjugation p ∈ C.B.E₀ ↔ g ∉ C.B.E₀ :=
  (Subgroup.mul_mem_iff_of_index_two C.B.index_E₀).trans (iff_false_right C.B.complexConjugation_notMem_E₀)

variable (k P) in
structure IsPlus : Prop where
  mem : ∀ {g}, g ∈ P ↔ g ∈ ofField p k ∨ g * complexConjugation p ∈ ofField p k
  normal : P.toSubgroup.Normal

omit hp in
theorem exists_plus (h : IsAbelianGalois ℚ k) : ∃ P : LimitField p, IsPlus k P := by
  obtain ⟨f, e⟩ := exists_res (p := p) h.to_normal
  have m (g) : g ∈ ofField p k ↔ f g = 1 := SetLike.ext_iff.1 e.symm g
  have i : (f (complexConjugation p))⁻¹ = f (complexConjugation p) := by rw [← map_inv, c_inv]
  let H : Subgroup (k ≃ₐ[ℚ] k) := ⟨⟨⟨{1, f (complexConjugation p)}, by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [mul_eq_one_iff_eq_inv, i]⟩, .inl rfl⟩,
    by rintro _ (rfl | rfl) <;> simp [i]⟩
  exact ⟨⟨H.comap f, Subgroup.isOpen_mono (e.ge.trans (Subgroup.ker_le_comap f H)) (ofField p k).isOpen⟩,
    fun {g} => by rw [m, m, map_mul, mul_eq_one_iff_eq_inv, i]; rfl, Subgroup.Normal.comap inferInstance f⟩

namespace IsPlus
variable (h : IsPlus k P)
include h

omit hp in
theorem le : ofField p k ≤ P := fun _ m => h.mem.2 (.inl m)

variable [IsCMField k] (hk : IsGround C k)
include hk

theorem sgn (m : g ∈ P) : C.sgn g = 1 := by
  obtain m | m := h.mem.1 m <;> simpa [hk.real] using (hk.le _ m).2.2
theorem mem_k (m : g ∈ P) (e : g ∈ C.B.LimitFieldOfE) : g ∈ ofField p k := (h.mem.1 m).resolve_right fun m => (mul_complexConjugation_mem_iff_notMem C).1 (hk.le _ m).1 e

theorem moves (m₀ : C.Moves g₀) (m : g ∈ P) : C.Moves (g₀ * g) := by
  refine ⟨by simp [m₀.1, h.sgn hk m], ?_⟩
  have a : g₀ * g ∈ C.B.LimitFieldOfE ↔ (g₀ ∈ C.B.LimitFieldOfE ↔ g ∈ C.B.LimitFieldOfE) := Subgroup.mul_mem_iff_of_index_two C.B.index_EL_eq_two
  have b : g₀ * g ∈ C.B.E₀ ↔ (g₀ ∈ C.B.E₀ ↔ g ∈ C.B.E₀) := Subgroup.mul_mem_iff_of_index_two C.B.index_E₀
  rw [a, b, m₀.2]
  obtain m | m := h.mem.1 m
  · simp [hk.le _ m]
  · simp [(mul_complexConjugation_mem_iff_notMem C).1 (hk.le _ m).1, (c_E₀ C).1 (hk.le _ m).2.1]

theorem exists_field (s₀ : C.sgn g₀ = 1) (tow : IsGaloisTower₂ (C.B.fld (ofField p k) g₀) 𝒦) [FiniteDimensional ℚ_[p] 𝒦] {T} (pT : p ∉ T) (T') :
    ∃ F : LimitField p, Relation.TransGen (Step T T') P F ∧ IsFixedField F.toSubgroup ∧ (∀ g, g * complexConjugation p * g⁻¹ ∈ F) ∧
      ∀ g, ∃ a, C.B.place a = C.B.place g ∧ C.B.fld F a = 𝒦 ∧ (C.sgn g = 1 → g₀⁻¹ * a ∈ P) := by
  have ex (t) : ∃ b, C.sgn b = t ∧ (t = 1 → b = g₀) := by
    by_cases e : t = 1
    · exact ⟨g₀, s₀.trans e.symm, fun _ => rfl⟩
    · exact (C.sgn_onto t).imp fun _ a => ⟨a, (absurd · e)⟩
  choose b hb b₁ using ex
  choose U fx hU using fun t => exists_global C.B 𝒦 (b t)
  have eq {g} {L : LimitField p} {H : Subgroup (PadicAbsoluteGaloisGroup₂ p)} (e : ∀ s, C.B.dec g s ∈ L ↔ s ∈ H) : (C.B.place g).D ⊓ L = H.map (C.B.dec g).toMonoidHom := by
    refine le_antisymm (fun x m => ?_) (Subgroup.map_le_iff_le_comap.2 fun s m => ⟨C.B.mem_D.2 ⟨s, rfl⟩, (e s).2 m⟩)
    obtain ⟨s, rfl⟩ := C.B.mem_D.1 m.1
    exact ⟨s, (e s).1 m.2, rfl⟩
  obtain ⟨F, st, fF, real, loc⟩ := exists_steps (F := P) (fun g e => h.le (fixed_of k g e))
    (h.normal.conj_mem _ (h.mem.2 (.inr (by rw [complexConjugation_sq₂]; exact one_mem _)))) T T' (fun t => C.B.place (b t)) U
    (fun t => ⟨⟨p, C.B.place_mem _⟩, fun ⟨l, m, e⟩ => pT (Filter.Germ.const_inj.1 (e.symm.trans (C.B.place_mem _)) ▸ m)⟩)
    (fun t t' g m e => by
      rw [← inv_inv g, ← C.B.place_mul] at e
      obtain ⟨s, e⟩ := C.B.place_eq_iff.1 e
      have := congrArg C.sgn e
      rwa [map_mul, map_mul, ← C.B.dec_one, C.sgn_dec, h.sgn hk (inv_mem m), hb, hb, mul_one, one_mul] at this) fx
    (fun t => by
      rw [eq (hU t), eq (H := (C.B.fld (ofField p k) g₀).fixingSubgroup) fun s => by
        rw [mem_fld, hk.loc, ← hk.loc (b t)]; exact ⟨fun m => h.mem_k hk m C.B.auxElement_mem_limitFieldOfE, (h.le ·)⟩]
      clear hU
      rename FiniteDimensional _ 𝒦 => fd
      clear fd
      induction tow with
      | refl => exact .refl
      | tail _ e ih =>
        refine ih.tail ⟨Subgroup.map_mono (IntermediateField.fixingSubgroup_le e.1), ?_⟩
        rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩
        refine ⟨s * u * s⁻¹, fun x => ?_, by simp only [map_mul, map_inv]⟩
        exact (congrArg s (hu ⟨_, e.2 s⁻¹ (Subgroup.inv_mem _ hs) x x.2⟩)).trans (s.apply_symm_apply _))
  refine ⟨F, st, fF, real, fun g => ?_⟩
  obtain ⟨s, m⟩ : ∃ s, C.B.dec₀ s * g * (b (C.sgn g))⁻¹ ∈ P := by
    have e : C.sgn (g * (b (C.sgn g))⁻¹) = 1 := by rw [map_mul, map_inv, hb, mul_inv_cancel]
    by_cases m : g * (b (C.sgn g))⁻¹ ∈ C.B.LimitFieldOfE
    · exact (hk.places _ m e).imp fun s m => h.le (by rwa [mul_assoc])
    · exact (hk.places _ ((mul_complexConjugation_mem_iff_notMem C).2 m) (by rw [map_mul, e, hk.real, mul_one])).imp fun s m => h.mem.2 (.inr (by simpa only [mul_assoc] using m))
  obtain ⟨γ, hγ, e⟩ : ∃ γ ∈ P, b (C.sgn g) * γ⁻¹ = C.B.dec₀ s * g := ⟨_, P.inv_mem (h.normal.mem_comm m), by group⟩
  obtain ⟨d, hd, l⟩ := loc (C.sgn g) γ hγ
  refine ⟨b (C.sgn g) * (γ * d)⁻¹, ?_, ?_, fun e => by rw [b₁ _ e, inv_mul_cancel_left]; exact inv_mem (mul_mem hγ hd.2)⟩
  · rw [← C.B.place_eq_iff.2 ⟨s, e⟩, C.B.place_mul, C.B.place_mul, inv_inv, inv_inv, mul_smul, Place.mem_D.1 hd.1]
  · refine .trans (congrArg IntermediateField.fixedField (Subgroup.ext fun s => ?_)) (InfiniteGalois.fixedField_fixingSubgroup 𝒦)
    change C.B.dec _ s ∈ F ↔ _
    rw [dec_mul, inv_inv, l _ (C.B.mem_D.2 ⟨s, rfl⟩), hU]

end IsPlus
end ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
