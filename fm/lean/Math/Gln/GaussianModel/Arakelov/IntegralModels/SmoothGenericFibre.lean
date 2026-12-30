import Gln.GaussianModel.Arakelov.IntegralModels.SegreEmbedding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Statement.Model
open GaussianVarieties RamanujanBound RamanujanBound.Variety Function Finset
open MvPolynomial (aeval)
open Weil (obj)
variable {X : Factor} (𝒳 : Model X)

theorem _root_.Arakelov.Statement.forms.scale_ring {σ ι A : Type} [Fintype ι] [CommRing A] [Algebra ℤ A] {b : σ → ι} {a f} (h : f ∈ forms b ℤ a) (t : ι → A) (v : σ → A) :
    aeval (fun s => t (b s) * v s) f = (∏ i, t i ^ (a i).toNat) * aeval v f := by
  classical
  refine forms.induction h (by simp) (by simp) (by simp +contextual [mul_add]) fun a s f d p => ?_
  obtain rfl | z := eq_or_ne f 0; · simp
  have : ∏ i, t i ^ ((a + hyper (b s)) i).toNat = (∏ i, t i ^ (a i).toNat) * ∏ i, if i = b s then t i else 1 :=
    .trans (prod_congr rfl fun i _ => by split_ifs with e <;> simp [hyper, e, Int.toNat_add (forms.nonneg d z _), pow_succ]) prod_mul_distrib
  rw [this]; simp [p]; ring

theorem exists_corner (x : (𝒳.var Qbar).Point) : ∃ j : 𝒳.Corner, ∀ i, (𝒳.system Qbar i).val (j i) ∉ x.ideal := Classical.skolem.1 fun i =>
  not_forall.1 fun k => x.relevant ((𝒳.system Qbar i).irr_le.trans (x.isPrime.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 k))))

variable {𝒳} in
theorem Segre.le_of_pt (S : 𝒳.Segre) {x y} (k : S.map.pt y ≤ S.map.pt x) : y ≤ x := (𝒳.var Qbar).le_of_forms fun s m => by
  obtain ⟨j, n⟩ := 𝒳.exists_corner x
  obtain ⟨d, le⟩ := Finite.exists_le (show 𝒳.ι → ℤ from s.deg)
  obtain ⟨p, h, e⟩ := s.mem
  let q := ∏ i, MvPolynomial.X (R := Qbar) (σ := 𝒳.Var) ⟨i, j i⟩ ^ (d - s.deg i).toNat
  obtain ⟨a, b⟩ := S.ring_retract (fun _ => d) (s.val * 𝒳.reduce _ q)
    ⟨p * q, forms.cast (forms.mul_mem h (forms.prod_mem _ fun _ _ => forms.pow_mem (forms.X_mem _) _)) (funext fun i => by simp [hyper, Pi.single_apply, le]), e ▸ rfl⟩
  have := (S.map.mem_pt a).1 (k ((S.map.mem_pt a).2 (b.symm ▸ Ideal.mul_mem_right _ _ m)))
  refine (x.isPrime.mem_or_mem (b ▸ this)).resolve_right ?_
  rw [map_prod, x.isPrime.prod_mem_iff]; exact fun ⟨i, _, m⟩ => n i (x.isPrime.mem_of_pow_mem _ (map_pow (𝒳.reduce Qbar) .. ▸ m))

theorem pureDim : (𝒳.var Qbar).PureDim X.d := fun x min => by
  obtain ⟨S⟩ : Nonempty 𝒳.Segre := inferInstance
  let e := OrderIso.ofSurjective (.ofMapLEIff S.map.pt fun _ _ => ⟨S.le_of_pt, (S.map.pt_mono ·)⟩) <| S.map.surjective_of_le fun z => by
    obtain ⟨p, m, l⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := z.ideal))
    obtain ⟨Q, h, rfl⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (LeftInverse.injective S.retract_ring) p m
    let T := (obj S.Z).e.system ()
    exact ⟨.of Q fun k => z.relevant <| T.irr_le.trans <| z.isPrime.radical_le_iff.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j =>
      l (h.radical_le_iff.2 k ((𝒳.polarises Qbar fun _ => by rw [S.deg]; exact Int.one_pos).mem_radical (S.map.map_mem (T.mem j)))),
      core_le.trans ((Ideal.comap_mono core_le).trans l)⟩
  refine (Nat.cast_injective (x.coheight_eq.symm.trans ((Order.coheight_orderIso e x).symm.trans (Point.coheight_eq _)))).trans ?_
  simpa [Blocks.dim, S.dim] using (obj S.Z).e.smooth.2 _ (e.isMin_apply.2 min)

theorem isSmooth : (𝒳.var Qbar).IsSmooth := (isSmooth_iff _).2 fun x => by
  obtain ⟨S⟩ : Nonempty 𝒳.Segre := inferInstance
  obtain ⟨j, n⟩ := 𝒳.exists_corner x
  let u (s : 𝒳.Var) := 𝒳.reduce Qbar (.X s)
  have this (k : 𝒳.Corner) : ∃ y, S.map.alg y = ∏ i, u ⟨i, k i⟩ :=
    ⟨_, (S.ring_retract 1 _ ⟨_, forms.map_mem (𝒳.word_mem k) (algebraMap ℤ Qbar), show 𝒳.reduce Qbar _ = _ by simp [word, u]⟩).2⟩
  choose y val using this
  have row (s : 𝒳.Var) : S.map.alg (y (update j s.1 s.2)) = (∏ i ∈ univ.erase s.1, u ⟨i, j i⟩) * u s :=
    (val _).trans ((prod_erase_mul _ _ (mem_univ s.1)).symm.trans congr($(prod_congr rfl fun i m => by simp [ne_of_mem_erase m]) * $(by simp)))
  have scale {A : Type} [CommRing A] [Algebra ℤ A] {v : 𝒳.Var → A} (h : ∀ f ∈ 𝒳.ideal, aeval v f = 0) (t : 𝒳.ι → A) : ∀ f ∈ 𝒳.ideal, aeval (fun s => t s.1 * v s) f = 0 :=
    𝒳.span_forms.ge.trans <| Ideal.span_le (I := RingHom.ker (aeval fun s : 𝒳.Var => t s.1 * v s)) |>.2 fun f ⟨m, a, d⟩ =>
      (forms.scale_ring d t v).trans (mul_eq_zero_of_right _ (h f m))
  let Φ := MvPolynomial.aevalTower S.map.alg fun i => u ⟨i, j i⟩
  let P := x.ideal.comap Φ
  have : Algebra.IsSmoothAt Qbar P := isSmoothAt_of_under (A := (obj S.Z).var.A) P <| by
    convert (obj S.Z).e.smooth.1.out.isSmoothAt_comap S.map (y := x) (by simp); ext; simp [P, Φ]
  let π := Localization.localAlgHom P x.ideal Φ rfl
  let ι := IsScalarTower.toAlgHom Qbar (MvPolynomial 𝒳.ι (obj S.Z).var.A) (Localization.AtPrime P)
  have comm (a) : π (ι a) = algebraMap _ _ (Φ a) := Localization.localRingHom_to_map _ _ _ rfl a
  obtain ⟨w, inv⟩ := (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨.C (y j), by simpa [P, Φ, val, x.isPrime.prod_mem_iff] using! n⟩).exists_left_inv
  let v (s : 𝒳.Var) := w * ι (.X s.1) * ι (.C (y (update j s.1 s.2)))
  have zero : ∀ f ∈ 𝒳.ideal, aeval v f = 0 := scale (v := fun s => ι (MvPolynomial.C (y (update j s.1 s.2)))) (t := fun i => w * ι (MvPolynomial.X i)) fun f m => by
    have : aeval (fun s : 𝒳.Var => y (update j s.1 s.2)) f = 0 := (map_eq_zero_iff S.map.alg (LeftInverse.injective S.retract_ring)).1 <| by
      simp only [Weil.map_aeval_int S.map.alg, row]
      exact scale (fun f m => (MvPolynomial.aeval_map_algebraMap Qbar u f).symm.trans
        (congr($(MvPolynomial.aeval_unique (𝒳.reduce Qbar)) _).symm.trans (reduce_eq_zero.2 (Ideal.mem_map_of_mem _ m)))) (fun k => ∏ i ∈ univ.erase k, u ⟨i, j i⟩) f m
    exact (Weil.map_aeval_int (ι.toRingHom.comp MvPolynomial.C) _ f).symm.trans (by rw [this, map_zero])
  let σ : (𝒳.var Qbar).A →ₐ[Qbar] _ := Ideal.Quotient.liftₐ (𝒳.idealOver Qbar) (aeval v) <|
    (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval v))).2 fun f m => (MvPolynomial.aeval_map_algebraMap Qbar v f).trans (zero f m)
  have back : π.comp σ = IsScalarTower.toAlgHom .. := Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun s => by
    refine (congrArg π (MvPolynomial.aeval_X v s)).trans (.trans ?_ (congr((π $inv) * algebraMap _ x.Ring (u s)).trans (by rw [map_one, one_mul]; rfl)))
    change _ = π (w * ι _) * _
    simp only [v, map_mul, comm, Φ, MvPolynomial.aevalTower_X, MvPolynomial.aevalTower_C, row, val j, ← prod_erase_mul _ _ (mem_univ s.1)]; ring
  have : IsLocalHom π := ⟨(Localization.isLocalHom_localRingHom P x.ideal Φ rfl).1⟩
  let ρ := IsLocalization.liftAlgHom (M := x.ideal.primeCompl) (S := x.Ring) (f := σ) fun a => .of_map π _ (by rw [← π.comp_apply, back]; exact IsLocalization.map_units ..)
  exact .of_split π ((Ideal.Quotient.mkₐ ..).comp ρ) (IsLocalization.algHom_ext x.ideal.primeCompl (AlgHom.ext fun a => (congrArg π (IsLocalization.lift_eq ..)).trans congr($back a)))

end Arakelov.Statement.Model
