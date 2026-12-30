import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyImage.ClosedSubrings
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyImage.Generators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedGeneratedSubring
open IsLocalRing ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath

variable {p : ℕ} [Fact p.Prime]

theorem main : ST.crystallineFamilyImage (p := p) := by
  classical
  intro C 𝒦 _ I _ E ϖ ok B w ρ z hl hw hz hρ crys
  have := ok.1
  have ϖ0 : ϖ ≠ 0 := fun h => NeZero.ne (p : IntegerSubring₂ E) (zero_dvd_iff.1 (by simpa [h] using ok.2.2.2.2.2))
  have pB : (p : B) ≠ 0 := NeZero.ne _
  set v : B := algebraMap (IntegerSubring₂ E) B ϖ with hv
  have v0 : v ≠ 0 := fun h => ϖ0 (IntegerSubring₂.injective _ pB (h.trans (map_zero _).symm))
  have ϖu : ¬ IsUnit ϖ := IntegerSubring₂.not_isUnit.2 ok.2.2.2.1
  have vm : v ∈ maximalIdeal B := fun h => ϖu (isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) B) ϖ h)
  obtain ⟨w', w'm, hw'⟩ := Ideal.mem_span_singleton_mul.1 hw
  choose z' z'm hz' using fun u i => Ideal.mem_span_singleton_mul.1 (hz u i)
  choose X Xm hX using fun u s i j => Ideal.mem_span_singleton_mul.1 (hρ u s i j)
  obtain ⟨S, fS, gen⟩ := exists_gens (n := 2 * C.b) 𝒦
  have := fS.to_subtype
  let σ := Unit ⊕ (I × Fin C.N) ⊕ (I × S × Fin (2 * C.b + 1) × Fin (2 * C.b + 1))
  let xs : σ → B := Sum.elim (fun _ => w') (Sum.elim (fun a => z' a.1 a.2) fun a => X a.1 a.2.1.1 a.2.2.1 a.2.2.2)
  have xm : ∀ i, xs i ∈ maximalIdeal B := by rintro (_ | _ | _); exacts [w'm, z'm _ _, Xm _ _ _ _]
  obtain ⟨f, hf⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal B) xs xm
  have := isCNL_mvPowerSeries₂ (R := IntegerSubring₂ E) (σ := σ)
  have := Fintype.ofFinite σ
  have fu : ∀ P, IsUnit (f P) → IsUnit P := fun P h => by
    have e : f P - algebraMap (IntegerSubring₂ E) B (MvPowerSeries.constantCoeff P) ∈ maximalIdeal B := by
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show P - MvPowerSeries.C (MvPowerSeries.constantCoeff P) ∈
          Ideal.span (Set.range fun i => (MvPowerSeries.X i : MvPowerSeries σ (IntegerSubring₂ E))) by
        have := (CA.mem_span_X_pow 1 Finset.univ (P - MvPowerSeries.C (MvPowerSeries.constantCoeff P))).2 fun d hd => by
          obtain rfl : d = 0 := by ext j; simpa using hd j (Finset.mem_univ j)
          simp
        simpa [pow_one, Set.image_univ] using this)
      have := congrArg f hc
      rw [map_sum, map_sub, show f (MvPowerSeries.C (MvPowerSeries.constantCoeff P)) = algebraMap (IntegerSubring₂ E) B _ from f.commutes _] at this
      rw [← this]
      exact sum_mem fun i _ => by rw [map_mul, hf]; exact Ideal.mul_mem_left _ _ (xm i)
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    by_contra n
    refine (show f P ∈ maximalIdeal B from ?_) h
    have := add_mem e (show algebraMap (IntegerSubring₂ E) B (MvPowerSeries.constantCoeff P) ∈ maximalIdeal B from
      fun u => n (isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) B) _ u))
    simpa using this
  let Zr := f.range
  have : CA.IsCNL Zr := CA.isCNL_of_surjective_of_nontrivial f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  have : IsLocalHom f.rangeRestrict.toRingHom := IsLocalHom.of_surjective _ f.rangeRestrict_surjective
  have gu : ∀ a : Zr, IsUnit (a : B) → IsUnit a := by
    rintro ⟨_, P, rfl⟩ h
    exact (fu P h).map f.rangeRestrict
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) Zr) := ⟨fun a h => isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) B) a (h.map Zr.val)⟩
  have : Finite (ResidueField Zr) := by
    have : Function.Surjective ((residue Zr).comp (algebraMap (IntegerSubring₂ E) Zr)) := by
      intro r
      obtain ⟨⟨_, P, rfl⟩, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨MvPowerSeries.constantCoeff P, Ideal.Quotient.eq.2 ?_⟩
      refine fun u => ?_
      have := fu _ (show IsUnit (f (MvPowerSeries.C (MvPowerSeries.constantCoeff P) - P)) by
        rw [map_sub, show f (MvPowerSeries.C (MvPowerSeries.constantCoeff P)) = algebraMap (IntegerSubring₂ E) B _ from f.commutes _]
        simpa using u.map Zr.val)
      simp [MvPowerSeries.isUnit_iff_constantCoeff] at this
    let ι : ResidueField (IntegerSubring₂ E) →+* ResidueField Zr := ResidueField.map (algebraMap (IntegerSubring₂ E) Zr)
    exact .of_surjective ι fun r => by
      obtain ⟨a, rfl⟩ := this r
      exact ⟨residue _ a, ResidueField.map_residue _ a⟩
  let Z : Dom E := { R := Zr }
  let g : Z →+* B := Zr.val.toRingHom
  have inj : Function.Injective g := Subtype.val_injective
  have gl : IsLocalHom g := ⟨gu⟩
  have gA : ∀ a, g (algebraMap (IntegerSubring₂ E) Z a) = algebraMap (IntegerSubring₂ E) B a := fun _ => rfl
  have mem : ∀ u s i j, X u s i j ∈ Zr := fun u s i j => by
    refine mem_range f.toRingHom (fun P hP h => hP (fu P h)) _ fun k => ?_
    obtain ⟨q, ⟨P, rfl⟩, hq⟩ := gen (ρ u) (hl u) v v0 vm (fun s => Matrix.of (X u s)) (fun s i j => Xm u s i j)
      (fun s i j => (hX u s i j).symm) Zr.toSubring (Zr.algebraMap_mem ϖ)
      (fun s m i j => ⟨MvPowerSeries.X (.inr (.inr (u, ⟨s, m⟩, i, j))), hf _⟩) k s i j
    exact ⟨P, hq⟩
  have fX : ∀ i, xs i ∈ Zr := fun i => ⟨_, hf i⟩
  let wZ' : Z := ⟨w', fX (.inl ())⟩
  let zZ' : I → Fin C.N → Z := fun u i => ⟨z' u i, fX (.inr (.inl (u, i)))⟩
  let XZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z := fun u s => Matrix.of fun i j => ⟨X u s i j, mem u s i j⟩
  let vZ : Z := algebraMap (IntegerSubring₂ E) Z ϖ
  let wZ : Z := vZ * wZ'
  let zZ : I → Fin C.N → Z := fun u i => 1 + vZ * zZ' u i
  let ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z := fun u s => Matrix.of fun i j => (1 : Mat (2 * C.b) Z) i j + vZ * XZ u s i j
  have ew : g wZ = w := hw'
  have ez : ∀ u i, g (zZ u i) = z u i := fun u i => by
    show (1 : B) + v * z' u i = _
    rw [hz']; ring
  have eρ : ∀ u s, (ρZ u s).map g = ρ u s := fun u s => by
    ext i j
    show g ((1 : Mat (2 * C.b) Z) i j + vZ * XZ u s i j) = _
    have o : g ((1 : Mat (2 * C.b) Z) i j) = (1 : Mat (2 * C.b) B) i j := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    rw [map_add, o, map_mul]
    show _ + v * X u s i j = _
    rw [hX, Matrix.sub_apply]; ring
  have gm : ∀ a : Z, g a ∈ maximalIdeal B → a ∈ maximalIdeal Z := fun a h u => h (u.map g)
  have piv : ∀ a : Z, g a ∈ maximalIdeal B → vZ * a ∈ piM ϖ Z := fun a h =>
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (gm a h)
  have cont : ∀ k, ∃ m, ∀ a : Z, g a ∈ maximalIdeal B ^ m → a ∈ maximalIdeal Z ^ k := fun k => by
    refine (CA.chevalley (fun m => (maximalIdeal B ^ m).comap g) (Antitone.directed_ge fun _ _ h => Ideal.comap_mono (Ideal.pow_le_pow_right h)) ?_ k).imp
      fun m h a ha => h ha
    rw [← Ideal.comap_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot g).1 inj
  have mZ : ∀ u s i j, (ρZ u s - 1) i j = vZ * XZ u s i j := fun u s i j => by
    rw [Matrix.sub_apply]; exact add_sub_cancel_left _ _
  have fam : DilationQuotientFamily C 𝒦 ϖ Z wZ ρZ zZ := by
    refine ⟨fun u => ⟨fun a b => Matrix.map_injective inj ?_, ?_, fun s i j h => ?_⟩, piv _ w'm, fun u i => ?_, fun u s i j => ?_, fun a k => ?_⟩
    · dsimp only
      rw [Matrix.map_mul, eρ, eρ, eρ, (hl u).mul]
    · refine DomainFamilyAlgebra.isCont_mat.2 fun i j => isCont_self_iff.2 fun k t => ?_
      obtain ⟨m, hm⟩ := cont k
      filter_upwards [isCont_self_iff.1 (DomainFamilyAlgebra.isCont_mat.1 (hl u).cont i j) m t] with t' ht
      refine hm _ ?_
      rw [map_sub]
      show ((ρZ u t').map g) i j - ((ρZ u t).map g) i j ∈ _
      rwa [eρ, eρ]
    · refine (hl u).res s i j ?_
      rw [← eρ, ← Matrix.map_one g (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub g)]
      exact h.map g
    · simpa only [zZ, add_sub_cancel_left] using piv _ (z'm u i)
    · rw [mZ]; exact piv _ (Xm u s i j)
    · let A' := Algebra.adjoin (IntegerSubring₂ E) {c : Z | algebraMap (IntegerSubring₂ E) Z ϖ * c = wZ ∨ (∃ u i, algebraMap (IntegerSubring₂ E) Z ϖ * c = zZ u i - 1) ∨
          (∃ u s i j, algebraMap (IntegerSubring₂ E) Z ϖ * c = (ρZ u s - 1) i j)}
      have hA : ∀ i, MvPowerSeries.X i ∈ A'.comap f.rangeRestrict := fun i => by
        refine Algebra.subset_adjoin ?_
        obtain _ | ⟨u, j⟩ | ⟨u, ⟨s, -⟩, j, l⟩ := i
        · exact .inl (congrArg (vZ * ·) (Subtype.ext (hf _)))
        · exact .inr (.inl ⟨u, j, (congrArg (vZ * ·) (Subtype.ext (hf _) : _ = zZ' u j)).trans (add_sub_cancel_left _ _).symm⟩)
        · exact .inr (.inr ⟨u, s, j, l, (congrArg (vZ * ·) (Subtype.ext (hf _) : _ = XZ u s j l)).trans (mZ u s j l).symm⟩)
      obtain ⟨P, rfl⟩ := f.rangeRestrict_surjective a
      obtain ⟨q, qA, e⟩ := exists_poly _ hA P k
      refine ⟨f.rangeRestrict q, qA, ?_⟩
      have := Ideal.mem_map_of_mem f.rangeRestrict.toRingHom e
      rw [Ideal.map_pow] at this
      simpa using Ideal.pow_right_mono (map_maximalIdeal_le f.rangeRestrict.toRingHom) k this
  have res : ∀ b : B.Pt, ∃ c : Z.Pt, c.f = b.f.comp g := fun b =>
    ⟨⟨b.f.comp g, fun a => (congrArg b.f (gA a)).trans (b.lin a), fun a => b.le _, fun a h => b.lt _ fun u => h (gu a u)⟩, rfl⟩
  have rep : ∀ (b : B.Pt) (c : Z.Pt), c.f = b.f.comp g → c.f wZ = b.f w ∧ (∀ u, pt (ρZ u) c = pt (ρ u) b) ∧
      ∀ u i, c.f (zZ u i) = b.f (z u i) := fun b c e => by
    refine ⟨?_, fun u => funext fun s => ?_, fun u i => ?_⟩
    · rw [e, RingHom.comp_apply, ew]
    · show (ρZ u s).map c.f = (ρ u s).map b.f
      rw [← eρ u s, e, RingHom.coe_comp, Matrix.map_map]
    · rw [e, RingHom.comp_apply, ez]
  refine ⟨Z, wZ, ρZ, zZ, g, fam, fun a h => inj ?_, inj, ⟨⟨gA, gl⟩, ew, eρ, fun u i b' b e => ?_⟩, ?_⟩
  · rw [map_zero]
    refine B.dense _ fun b _ => ?_
    obtain ⟨c, hc⟩ := res b
    obtain ⟨e1, e2, e3⟩ := rep b c hc
    have := h c (by
      obtain ⟨m, h1, h2, h3, h4⟩ := crys b
      refine ⟨m, e1.trans h1, h2, h3, fun u => ?_⟩
      rw [e2 u, show (fun i => c.f (zZ u i)) = fun i => b.f (z u i) from funext (e3 u)]
      exact h4 u)
    rwa [hc] at this
  · exact ((rep b' b e).2.2 u i).symm
  · rintro w₀ V z₀ ⟨b, h1, h2, h3⟩
    obtain ⟨c, hc⟩ := res b
    obtain ⟨e1, e2, e3⟩ := rep b c hc
    exact ⟨c, e1.trans h1, (funext e2).trans h2, fun u i => (e3 u i).trans (h3 u i)⟩

end ArtinAllFieldsProofs.ClosedGeneratedSubring
