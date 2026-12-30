import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Product.Main
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Resolutions
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import Gln.GaussianModel.Ramanujan.Averaging.Main

namespace RamanujanBound.Variety

open CategoryTheory TensorProduct

variable {k : Type} [Field k] {X Y : Variety k}

namespace Mod

variable {f : Map Y X} {M : X.Mod}

private theorem exists_step {K F P M N : X.Mod} (e : F ≅ P) (j : K ⟶ P) (v : P ⟶ M) (u : M ⟶ N) (hj : X.InjOn .univ j.hom) (z : ∀ m, v (j m) = 0)
    (ex : X.ExactOn .univ j.hom v.hom) (hv : X.SurjOn .univ v.hom) (i : X.InjOn .univ u.hom) (s : X.SurjOn .univ u.hom) :
    ∃ (w : F ⟶ N) (u' : K ⟶ ker w), X.SurjOn .univ w.hom ∧ X.InjOn .univ u'.hom ∧ X.SurjOn .univ u'.hom := by
  have e₁ m : e.hom (e.inv m) = m := congr($e.inv_hom_id m)
  have e₂ m : e.inv (e.hom m) = m := congr($e.hom_inv_id m)
  refine ⟨e.hom ≫ v ≫ u, lift (j ≫ e.inv) _ fun m => by simp [e₁, z], (s.comp hv).comp (.of_surjective fun m => ⟨_, e₁ m⟩),
    Variety.injOn_iff.2 fun x h m k => Variety.injOn_iff.1 hj x h m ?_, Variety.surjOn_iff.2 fun x h m => ?_⟩
  · rw [← e₁ (j m), show e.inv (j m) = 0 from congrArg Subtype.val k, map_zero]
  · obtain ⟨a, ha, k⟩ := Variety.injOn_iff.1 i x h (v (e.hom m.1)) m.2
    obtain ⟨c, hc, w, k⟩ := (Variety.exactOn_iff z).1 ex x h _ ((map_smul v.hom a _).trans k)
    exact ⟨c * a, x.isPrime.mul_notMem hc ha, w, Subtype.ext (show e.inv (j w) = (c * a) • m.1 by rw [k, map_smul, map_smul, e₂, mul_smul])⟩

private theorem pullLin_zero {K P M : X.Mod} (j : K ⟶ P) (v : P ⟶ M) (z : v.hom ∘ₗ j.hom = 0) (m) : f.pullLin v.hom (f.pullLin j.hom m) = 0 := by
  let _ := f.ring.toAlgebra
  have : v.hom.baseChange Y.A ∘ₗ j.hom.baseChange Y.A = 0 := by rw [← LinearMap.baseChange_comp, z, LinearMap.baseChange_zero]
  exact LinearMap.congr_fun this m

theorem Resolved.pull_of_flat {l : List X.G} (h : M.Resolved l) (flat : X.FlatOn .univ M) {N : Y.Mod} (u : f.pull M ⟶ N) (i : Y.InjOn .univ u.hom)
    (s : Y.SurjOn .univ u.hom) : N.Resolved (l.map f.deg) := by
  induction l generalizing M N with
  | nil => trivial
  | cons b l ih =>
    obtain ⟨ι, v, n, h⟩ := h
    have e : (Y.free fun _ : ι => -f.deg b) ≅ f.pull (X.free fun _ : ι => -b) := map_neg f.deg b ▸ (f.pullFree _).symm
    let j : ker v ⟶ _ := incl _ _
    have ex : X.ExactOn .univ j.hom v.hom := .of_exact (LinearMap.exact_subtype_ker_map _)
    have onto := SurjOn.of_null (S := .univ) n
    obtain ⟨w, u', hw, i', s'⟩ := exists_step e (f.pullMap j) (f.pullMap v) u (flat.injOn_pull (u := j) (.of_injective Subtype.val_injective) ex onto f)
      (pullLin_zero j v (LinearMap.ext fun m => m.2)) (ex.pull f onto) (onto.pull f) i s
    exact ⟨ι, w, (surjOn_univ w).1 hw, ih h (flatOn_of_flat.ker flat onto) u' i' s'⟩

theorem Resolvable.pull_of_flat (h : M.Resolvable) (flat : X.FlatOn .univ M) : (f.pull M).Resolvable := fun n =>
  let ⟨_, e, r⟩ := h n
  ⟨_, (List.length_map _).trans e, r.pull_of_flat flat (𝟙 _) (.of_injective Function.injective_id) (.of_surjective Function.surjective_id)⟩

theorem resolved_of_subsingleton {M : X.Mod} (h : Subsingleton M) : ∀ l, M.Resolved l
  | [] => trivial
  | _ :: l => ⟨Empty, 0, fun m => Subsingleton.elim 0 m ▸ zero_mem _, resolved_of_subsingleton inferInstance l⟩

theorem resolvable_const_twist (U : Type) [AddCommGroup U] [Module k U] (g : X.G) : ((X.const U).twist g).Resolvable
  | 0 => ⟨[], rfl, trivial⟩
  | n + 1 => by
    let b := (Module.Basis.ofVectorSpace k U).baseChange X.A
    refine ⟨-g :: .replicate n 0, by simp, _, ⟨b.repr.symm.toLinearMap, fun {h x} m => ?_⟩, Quotient.ind fun x => ?_, resolved_of_subsingleton ⟨fun x y => ?_⟩ _⟩
    · rw [Submodule.mem_iInf, neg_neg] at m
      rw [b.coe_repr_symm, Finsupp.linearCombination_apply]
      exact sum_mem fun i _ => by simpa [b, smul_tmul'] using tmul_mem_constDeg (X := X) (m i) i.1
    · exact Set.mem_of_eq_of_mem ((Submodule.Quotient.mk_eq_zero b.repr.symm.toLinearMap.range).2 (b.repr.symm.surjective x)) (zero_mem _)
    · exact Subtype.ext (b.repr.symm.injective (x.2.trans y.2.symm))

end Mod

namespace Covering

variable {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {p : ℕ} {F : Fld p}

noncomputable def Lamination.toWeakLamination (L : C.Lamination 𝒞 F) : C.Laminates 𝒞 F := { L with
  N := (X.const L.U).twist L.deg
  flat := flatOn_of_flat (M := X.A ⊗[k] L.U)
  resolvable := Mod.resolvable_const_twist _ _
  e_mem B y n γ := (L.e_mem B y n γ).imp fun _ => .imp_right (.imp fun _ => .imp_left fun h => Mod.mem_of_eq (X.const L.U) h (by abel))
  symbols ι D o := (L.symbols ι D o).map fun S => ⟨S.toRandomOps, S.σ.liftBaseChange X.A,
    fun h => constDeg_induction h (fun _ a u => smul_mem_formal (M := X.const S.R) a (S.σ_mem u)) fun _ _ a b => by rw [map_add]; exact add_mem a b,
    fun γ (m : X.A ⊗[k] L.U) => by induction m <;> simp_all [S.σ_shift], S.σ_e⟩ }

theorem IsLamination.weak (L : C.IsLamination 𝒞) : C.IsWeakLamination 𝒞 := ⟨L.projective, L.integral, L.weakLef, L.entropy, fun p _ _ => by
  obtain ⟨F, _⟩ := exists_isHard p
  obtain ⟨F', ⟨j⟩, ⟨Λ⟩⟩ := L.out F
  exact ⟨F', .map j.toEmb, ⟨Λ.toWeakLamination⟩⟩⟩

noncomputable def Laminates.back {D : Y.Covering Γ} (L : C.Laminates 𝒞 F) (f : D.Arrow C) [f.Linear] (h : ∀ γ, f.group γ = γ)
    (d : ∀ s : X.Form, s.val ∉ X.torsion X.A → f.ring s.val ∉ Y.torsion Y.A) : D.Laminates 𝒞 F where
  N := f.toMap.pull L.N
  flat := L.flat.pull f.toMap
  resolvable := L.resolvable.pull_of_flat L.flat
  e B := f.pull (f.toPull L.N) (L.e B)
  e_mem B := map_zero f.deg ▸ f.pull_mem (M' := f.toMap.pull L.N) (fun _ _ => f.toPull_mem) (L.e_mem B)
  e_sup d := by rw [L.e_sup d, map_add]
  e_shift γ B := by rw [f.shift_pull, h, L.e_shift]
  c := f.form L.c
  c' := f.form L.c'
  frameDeg := f.deg L.frameDeg
  c_ne := d _ L.c_ne
  c'_ne := d _ L.c'_ne
  label ι D o := let ⟨M, e⟩ := L.label ι D o; ⟨M.back f h, congrArg f.deg e⟩
  symbols ι E o := (L.symbols ι E o).elim fun S => by
    obtain ⟨σ, e⟩ : ∃ σ : f.toMap.pull L.N →ₗ[Y.A] D.Germs (Y.A ⊗[k] S.R), ∀ m, σ (f.toPull L.N m) = f.back (S.σ m) :=
      ⟨_, f.descLin_toPull ((f.pull (f.const S.R)).comp S.σ)⟩
    have smul (b : Y.A) m : σ (b • f.toPull L.N m) = b • f.back (S.σ m) := (σ.map_smul b (f.toPull L.N m)).trans (congrArg (b • ·) (e m))
    have mem {g} {x : f.toMap.pull L.N} (m : x ∈ (f.toMap.pull L.N).deg g) : σ x ∈ D.formal (Y.const S.R) (g + f.deg L.c.deg) :=
      f.pull_induction (C := fun x => σ x ∈ D.formal (Y.const S.R) (g + f.deg L.c.deg)) m (fun _ _ b a n m w => Set.mem_of_eq_of_mem (smul b n)
        (smul_mem_formal (M := Y.const S.R) a (f.back_mem (S.σ_mem m)) (by rw [f.deg.map_add, ← w, add_assoc])))
        fun x y a b => Set.mem_of_eq_of_mem (σ.map_add x y) (Submodule.add_mem _ a b)
    refine ⟨S.toRandomOps, σ, mem, fun γ => (f.toMap.pull L.N).induction (fun _ _ m => f.pull_induction m (fun _ _ _ _ _ _ _ => ?_)
      fun _ _ a b => by simp only [map_add, a, b]) fun _ _ a b => by simp only [map_add, a, b], fun B => ?_⟩
    swap
    · simp only [map_smul, e, f.shift_back, h, S.σ_shift, f.back_mapGerms]
    · exact (f.pull_bind _ (f.const S.R) e _).symm.trans ((congrArg f.back (S.σ_e B)).trans (f.back_toGerms ..))

private theorem not_torsion [X.Integral] {f : Map Y X} (h : Function.Surjective f.pt) (s : X.Form) (n : s.val ∉ X.torsion X.A) :
    f.ring s.val ∉ Y.torsion Y.A := fun t => by
  obtain ⟨y, e⟩ := h X.generic
  obtain ⟨u, hu, z⟩ := mem_torsion_iff_forms.1 t y
  rw [← X.generic_ideal, ← e, f.mem_pt s.mem] at n
  exact (y.isPrime.mem_or_mem_of_mul_eq_zero z).elim hu n

variable (𝒞) in
theorem IsWeakLamination.of_hom [L : C.IsWeakLamination 𝒞] [Y.Projective] [Y.Integral] {D : Y.Covering Γ} (f : D.Hom C) [l : f.Linear]
    (h : Function.Surjective f.pt) : D.IsWeakLamination 𝒞 := by
  obtain ⟨_, _, w, entropy, out⟩ := L
  have z : Y.zeros (C.I.map f.ring) = D.Z := Set.ext fun _ => f.le_pt.symm.trans f.mem_Z.symm
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (zeros_subset_iff.1 z.ge) (IsNoetherian.noetherian _)
  let a : D.Arrow C := ⟨f.toMap, .id _, n, le, f.move_eq⟩
  have : a.Linear := l
  exact ⟨‹_›, ‹_›, (w.comap f.toMap h).of_zeros_eq z, entropy, fun p _ _ => (out p).imp fun _ => .imp_right (.map (·.back a (fun _ => rfl) (not_torsion h)))⟩

end Covering

end RamanujanBound.Variety
