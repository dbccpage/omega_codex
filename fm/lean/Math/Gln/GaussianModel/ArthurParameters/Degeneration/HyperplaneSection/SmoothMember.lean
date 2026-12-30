import Gln.GaussianModel.ArthurParameters.Degeneration.HyperplaneSection.DetectingSubvariety
import Gln.GaussianModel.ArthurParameters.Degeneration.HyperplaneSection.ImageDimension
import Gln.GaussianModel.ArthurParameters.Degeneration.HyperplaneSection.DimensionCount

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Carrier Total Glue Filter Module
open Test (chern)
variable {k : Type} [Field k] [IsGround k] {X : Variety k} [X.Projective] [X.Integral] {Γ : Type} [Group Γ] {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k}
  {𝒦 : Carrier C T} {D : Datum 𝒦}
set_option linter.unusedSectionVars false

theorem Hyper.finrank_comap {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B] [FiniteDimensional k A] [FiniteDimensional k B]
    {f : A →ₗ[k] B} (s : Function.Surjective f) (U : Submodule k B) : finrank k (U.comap f) + finrank k B = finrank k A + finrank k U := by
  have := (U.mkQ ∘ₗ f).finrank_range_add_finrank_ker
  rw [(U.mkQ ∘ₗ f).range_eq_top.2 (U.mkQ_surjective.comp s), finrank_top, LinearMap.ker_comp, U.ker_mkQ] at this
  have := U.finrank_quotient_add_finrank
  omega

theorem Hyper.exists_contract {σ : Type} [Fintype σ] (τ : Type) {a : σ → k} (n : a ≠ 0) :
    ∃ f : (τ × σ → k) →ₗ[k] τ → k, Function.Surjective f ∧ ∀ c, f c = fun l => ∑ i, c (l, i) * a i := by
  classical
  obtain ⟨j, n : a j ≠ 0⟩ := Function.ne_iff.1 n
  exact ⟨⟨⟨fun c l => ∑ i, c (l, i) * a i, fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]⟩, fun _ _ => by ext; simp [Finset.mul_sum, mul_assoc]⟩,
    fun b => ⟨fun p => if p.2 = j then b p.1 / a j else 0, by simp [n]⟩, fun _ => rfl⟩

section
variable {N : Variety k} [N.Projective] {σ τ ι : Type} [Fintype σ] [Fintype τ] (E : N.System σ) (S S' : N.System τ)

theorem Hyper.pair_mem {P : AddSubgroup N.G} (a : E.deg ∈ P) (b : S.deg ∈ P) (c : S'.deg ∈ P) (g) : (E.map.pair (S.map.pair S'.map)).deg g ∈ P :=
  P.add_mem (zsmul_mem a g.1) (P.add_mem (zsmul_mem b g.2.1) (zsmul_mem c g.2.2))

theorem Hyper.exists_coefficients {r : ℕ} (v : ι → Fin r → N.A) (n : ℕ)
    (h : ∀ w, ∃ y, w ≤ y ∧ IsMax y ∧ ∃ U : Submodule k (Fin r → k), ((E.map.pair (S.map.pair S'.map)).pt w).dim + finrank k U < r + n ∧
      ∀ x : N.Point, IsMax x → (∀ c : σ → k, ∑ i, c i • E.val i ∈ x.ideal ↔ ∑ i, c i • E.val i ∈ y.ideal) →
        ∀ ξ : Fin r → k, (∀ δ, ∑ l, ξ l • v δ l ∈ x.ideal) → ξ ∈ U) :
    ∃ (A : Fin r → N.A) (B : Fin n → N.A), (∀ l, A l ∈ N.deg S.deg) ∧ (∀ l, B l ∈ N.deg S'.deg) ∧
      ∀ w : N.Point, (∀ l, B l ∈ w.ideal) → ∃ δ, ∑ l, A l * v δ l ∉ w.ideal := by
  let ε := Fin r × τ ⊕ Fin n × τ
  let A (e : ε → k) l := ∑ i, e (.inl (l, i)) • S.val i
  let B (e : ε → k) l := ∑ i, e (.inr (l, i)) • S'.val i
  let F : ι ⊕ Fin n → ε → N.A := Sum.elim (fun δ => Sum.elim (fun p => S.val p.2 * v δ p.1) 0) fun l => Sum.elim 0 fun p => if p.1 = l then S'.val p.2 else 0
  have F₁ (e : ε → k) δ : ∑ i, e i • F (.inl δ) i = ∑ l, A e l * v δ l := by simp [ε, F, A, Fintype.sum_prod_type, Finset.sum_mul]
  have F₂ (e : ε → k) l : ∑ i, e i • F (.inr l) i = B e l := by simp [ε, F, B, Fintype.sum_prod_type]
  suffices ∃ e : ε → k, ∀ y : N.Point, ∃ j, ∑ i, e i • F j i ∉ y.ideal by
    obtain ⟨e, h⟩ := this
    refine ⟨A e, B e, fun l => sum_mem fun i _ => Submodule.smul_mem _ _ (S.mem i), fun l => sum_mem fun i _ => Submodule.smul_mem _ _ (S'.mem i), fun w z => ?_⟩
    obtain ⟨δ | l, n⟩ := h w
    exacts [⟨δ, by rwa [F₁] at n⟩, (n (F₂ e l ▸ z l)).elim]
  refine exists_nowhere (E.map.pair (S.map.pair S'.map)) F fun w => ?_
  obtain ⟨y, l, max, U, dim, forced⟩ := h w
  obtain ⟨c, -, hc⟩ := exists_along_system E (E.map.isMax_pt max)
  obtain ⟨a, ne, ha⟩ := exists_along_system S (S.map.isMax_pt max)
  obtain ⟨a', ne', ha'⟩ := exists_along_system S' (S'.map.isMax_pt max)
  obtain ⟨u, onto, hu⟩ := exists_contract (Fin r) ne
  obtain ⟨u', onto', hu'⟩ := exists_contract (Fin n) ne'
  let split := LinearEquiv.sumArrowLequivProdArrow (Fin r × τ) (Fin n × τ) k k
  refine ⟨y, l, max, (U.map (.inl k _ _)).comap (u.prodMap u' ∘ₗ split.toLinearMap), ?_, fun x max same e bad => ?_⟩
  · have := finrank_comap (f := u.prodMap u' ∘ₗ split.toLinearMap) ((onto.prodMap onto').comp split.surjective) (U.map (.inl k _ _))
    have le' := Submodule.finrank_map_le (.inl k _ (Fin n → k)) U
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fintype_fun_eq_card] at this
    simp only [ε]; omega
  have e₁ : E.map.pt x = E.map.pt y := by simpa only [← Map.pt_comp, Map.fst_pair] using congrArg (Variety.fst _ _).pt same
  have e₂ : (S.map.pair S'.map).pt x = (S.map.pair S'.map).pt y := by simpa only [← Map.pt_comp, Map.snd_pair] using congrArg (Variety.snd _ _).pt same
  have e₃ : S.map.pt x = S.map.pt y := by simpa only [← Map.pt_comp, Map.fst_pair] using congrArg (Variety.fst _ _).pt e₂
  have e₄ : S'.map.pt x = S'.map.pt y := by simpa only [← Map.pt_comp, Map.snd_pair] using congrArg (Variety.snd _ _).pt e₂
  refine ⟨u (e ∘ .inl), forced x max (fun c => ((hc e₁).smul_mem c).trans ((hc rfl).smul_mem c).symm) _ fun δ => ?_,
    Prod.ext rfl ((hu' _).trans (funext fun l => ?_)).symm⟩
  · rw [hu]
    exact (((ha e₃).comb fun l i => e (.inl (l, i))).sum_mem _).1 (F₁ e δ ▸ bad (.inl δ))
  exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans (((ha' e₄).smul_mem fun i => e (.inr (l, i))).1 (show B e l ∈ x.ideal from F₂ e l ▸ bad (.inr l)))

end

open TrivSqZeroExt in
theorem Hyper.exists_leibniz {A K σ : Type} [CommRing A] [CommRing K] (κ : MvPolynomial σ A →+* K) (δ : A →+ K)
    (h : ∀ a b, δ (a * b) = κ (.C a) * δ b + δ a * κ (.C b)) (τ : σ → K) :
    ∃ d : MvPolynomial σ A →+ K, (∀ F G, d (F * G) = κ F * d G + d F * κ G) ∧ (∀ a, d (.C a) = δ a) ∧ ∀ s, d (.X s) = τ s := by
  have one : δ 1 = 0 := by simpa using h 1 1
  let φ : A →+* TrivSqZeroExt K K := ⟨⟨⟨fun a => .inl (κ (.C a)) + .inr (δ a), by simp [one]⟩, fun a b => by ext <;> simp [h]⟩, by simp, fun a b => by ext <;> simp⟩
  let Φ := MvPolynomial.eval₂Hom φ fun s => .inl (κ (.X s)) + .inr (τ s)
  have e F : (Φ F).fst = κ F := RingHom.congr_fun (f := (fstHom K K K).toRingHom.comp Φ) (MvPolynomial.ringHom_ext (by simp [Φ, φ]) (by simp [Φ])) F
  exact ⟨(sndHom K K).toAddMonoidHom.comp Φ, by simp [e], by simp [Φ, φ], by simp [Φ]⟩

namespace Datum

theorem singular {r : ℕ} {π : Fin r → D.R.M.A} {A : Fin r → D.W.A} {B : Fin (D.n + 1) → D.W.A} {P : D.W.Point} {b : D.W.A}
    (hπ : ∀ l, D.proj.ring (π l) ∈ P.ideal) (eqn : ∀ l, D.eqn l ∈ P.ideal) (s : D.proj.ring (D.s false) ∉ P.ideal) (nb : b ∉ P.ideal)
    (h : b * (∑ l, A l * D.proj.ring (π l) + ∑ l, B l * D.eqn l) ∈ P.ideal * P.ideal) :
    (∀ l, B l ∈ P.ideal) ∧ ∀ δ : Derivation k D.R.M.A D.R.M.A, ∑ l, A l * D.proj.ring (δ (π l)) ∈ P.ideal := by
  obtain ⟨K, _, κ, ker⟩ : ∃ (K : Type) (_ : Field K) (κ : D.W.A →+* K), ∀ {a}, κ a = 0 ↔ a ∈ P.ideal :=
    ⟨P.ideal.ResidueField, inferInstance, algebraMap _ _, Ideal.algebraMap_residueField_eq_zero⟩
  have key (δ : D.R.M.A →+ K) (leib : ∀ a b, δ (a * b) = κ (D.proj.ring a) * δ b + δ a * κ (D.proj.ring b)) (τ : D.Var → K) :
      ∑ l, κ (A l) * δ (π l) + ∑ l, κ (B l) * (κ (D.proj.ring (D.s false)) * τ (false, l) + δ (D.s false) * κ (D.v false l) -
        (κ (D.proj.ring (D.s true)) * τ (true, l) + δ (D.s true) * κ (D.v true l))) = 0 := by
    obtain ⟨d, mul, c, v⟩ : ∃ d : D.W.A →+ K, (∀ F G, d (F * G) = κ F * d G + d F * κ G) ∧ (∀ a, d (D.proj.ring a) = δ a) ∧ ∀ s, d (var D.d D.theta s) = τ s :=
      Hyper.exists_leibniz κ δ leib τ
    have z := Submodule.mul_induction_on (C := fun F => d F = 0) h (fun _ a _ b => by simp [mul, ker.2 a, ker.2 b]) (by simp +contextual)
    simp only [mul, map_add, map_sum, map_mul κ, ker.2 (hπ _), ker.2 (eqn _), mul_zero, Finset.sum_const_zero, add_zero] at z
    simpa only [Datum.eqn, map_sub, mul, c, v] using (mul_eq_zero.1 z).resolve_left (ker.not.2 nb)
  have first l : B l ∈ P.ideal := by simpa [Pi.single_apply, ker, s] using key 0 (by simp) (Pi.single (false, l) 1)
  exact ⟨first, fun δ => ker.1 (by simpa [ker.2 (first _)] using key (.mk' (fun a => κ (D.proj.ring (δ a))) (by simp)) (fun a b => by simpa using mul_comm _ _) 0)⟩

namespace Target
variable (N : D.Target)

def cls : D.R.M.G →+ End ℂ (Hyper.Class N.V) := (Test.chernHom ..).comp (N.i.deg.comp D.proj.deg)

theorem cls_eq {γ : D.R.M.G} {b : Bool → ℤ} (h : ∑ i, b i • 𝒦.L i = D.fst γ) : N.cls γ = (b true : ℂ) • N.cls (D.R.rational.deg (𝒦.L true)) := by
  have one γ : N.cls γ = N.cls (D.R.rational.deg (D.fst γ)) := sub_eq_zero.1 <| (map_sub ..).symm.trans <| mem_of_fst (S := N.cls.ker)
    (fun c => Test.chern_eq_zero (N.i.form (D.proj.form (D.R.form c))) fun w _ => mem_proj.not.1 (off w c)) (by rw [map_sub, fst_deg, sub_self])
  have two : N.cls (D.h false) = 0 := Test.chern_eq_zero (N.i.form (D.proj.form ⟨_, _, D.s_mem false⟩)) fun w _ => mem_proj.not.1 (s_notMem (mem_core w) (over_pt w))
  rw [one, show D.fst _ = _ from D.h_fst _, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero_iff_right (mod_cast D.A_pos.ne')] at two
  rw [one, ← h]
  simp only [Fintype.sum_bool, map_add, map_zsmul, two, smul_zero, add_zero, Int.cast_smul_eq_zsmul]

theorem mem_plane {γ : D.R.M.G} (h : γ ∈ D.lattice) (j : ℕ) : N.i.deg (D.proj.deg γ + j • D.ω) ∈
    Hyper.plane (N.i.deg (D.proj.deg (D.R.rational.deg (𝒦.L true)))) (N.i.deg (D.ω - D.proj.deg (D.h true + D.e))) := by
  generalize e : Hyper.plane (N := N.V) _ _ = S
  have one {γ} (h : γ ∈ D.lattice) : N.i.deg (D.proj.deg γ) ∈ S := by
    obtain ⟨b, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
    exact e ▸ Submodule.mem_span_pair.2 ⟨b true, 0, by rw [zero_smul, add_zero]; exact (N.cls_eq h).symm⟩
  have two : N.i.deg (D.ω - D.proj.deg (D.h true + D.e)) ∈ S := e ▸ Submodule.subset_span (R := ℂ) (.inr rfl)
  have := add_mem two (one (add_mem (D.h_mem true) D.e_mem))
  rw [← map_add, sub_add_cancel] at this
  rw [map_add, map_nsmul]
  exact add_mem (one h) (nsmul_mem this j)

theorem dim_le {Q : Variety k} [Q.Projective] (f : Map N.V Q) [f.Linear]
    (plane : ∀ g, f.deg g ∈ Hyper.plane (N.i.deg (D.proj.deg (D.R.rational.deg (𝒦.L true)))) (N.i.deg (D.ω - D.proj.deg (D.h true + D.e))))
    {w : N.V.Point} {d : ℕ} {b : Bool → ℕ} {n : 𝒦.Sites → ℤ} {s : Fin (d + 1) → D.R.M.A} (pos : 0 < b true) (mem : ∀ j, s j ∈ D.R.M.deg (∑ i, b i • 𝒦.L i, n))
    (free : ∀ x y, N.toX.pt w ≤ x → D.R.Over y x → ∃ j, s j ∉ y.ideal) : (f.pt w).dim < d + (D.n + 1) := by
  have o := w.over.on
  have line := Hyper.chern_pow (g := N.i.deg (D.ω - D.proj.deg (D.h true + D.e))) o.1 (fun l => N.i.ring (D.v true l))
    (fun l => N.i.map_mem (var_mem (d := D.d) (θ := D.theta) (true, l))) fun w _ => exists_ring_var_notMem_ideal w
  refine (Hyper.small_of_pow (V := w.sheaf) (m := d) ?_ line le_rfl).dim_lt f plane (supp_quot_ring.ge (le_refl w.ideal))
  have : (N.cls ((∑ i, b i • 𝒦.L i, n) : 𝒦.Deg) ^ (d + 1)) (Hyper.cl w.sheaf) = 0 := Hyper.chern_pow o.1 (fun l => N.i.ring (D.proj.ring (s l)))
    (fun l => N.i.map_mem (D.proj.map_mem (mem l))) fun x m => (free _ _ (N.toX.pt_mono (o.2 m)) (over_pt x)).imp fun _ => mem_proj.not.1
  rw [N.cls_eq (b := fun i => b i) (by simp only [natCast_zsmul]; rfl), smul_pow, LinearMap.smul_apply] at this
  exact (smul_eq_zero.1 this).resolve_left (by simp [pos.ne'])

theorem exists_coefficients (det : D.R.Detects N.x) : ∃ γ ∈ D.lattice, ∃ (r : ℕ) (π : Fin r → D.R.M.A), (∀ l, π l ∈ D.R.M.deg γ ∧ π l ∈ N.y.ideal) ∧
    ∀ g g' : N.V.G, N.V.Generated g → N.V.Generated g' →
      {g, g'} ⊆ (Hyper.plane (N.i.deg (D.proj.deg (D.R.rational.deg (𝒦.L true)))) (N.i.deg (D.ω - D.proj.deg (D.h true + D.e))) : Set N.V.G) →
      ∃ (A : Fin r → N.V.A) (B : Fin (D.n + 1) → N.V.A), (∀ l, A l ∈ N.V.deg g) ∧ (∀ l, B l ∈ N.V.deg g') ∧
        ∀ w : N.V.Point, (∀ l, B l ∈ w.ideal) → ∃ δ : Derivation k D.R.M.A D.R.M.A, ∑ l, A l * N.i.ring (D.proj.ring (δ (π l))) ∉ w.ideal := by
  obtain ⟨r, b, n, n', π, σ, _, b', η, hπ, dη, free, cover⟩ := det.out
  refine ⟨((b • 𝒦.L false, n) : 𝒦.Deg), AddSubgroup.mem_comap.2 (nsmul_mem (L_mem (𝒦 := 𝒦) false) b), r, π, fun l => (hπ l).imp_right (· _ N.above), fun g g' a a' plane => ?_⟩
  obtain ⟨S, rfl⟩ := a.exists_system N.V.dim.lt_succ_self
  obtain ⟨S', rfl⟩ := a'.exists_system N.V.dim.lt_succ_self
  let j := D.proj.comp N.i
  let E : N.V.System σ := ⟨_, fun i => j.alg (η i), fun i => j.map_mem (dη i),
    (irr_le_radical_span fun i => j.form ⟨_, _, dη i⟩).2 fun w => (free _ _ (le_toX w) (over_pt w)).imp fun _ => mem_proj.not.1⟩
  have hE := N.mem_plane (γ := ((∑ i, b' i • 𝒦.L i, n') : 𝒦.Deg)) (AddSubgroup.mem_comap.2 (sum_mem (t := .univ) fun i _ => nsmul_mem (L_mem (𝒦 := 𝒦) i) (b' i))) 0
  rw [zero_nsmul, add_zero] at hE
  refine Hyper.exists_coefficients E S S' (fun (δ : Derivation k D.R.M.A D.R.M.A) l => j.alg (δ (π l))) (D.n + 1) fun w => ?_
  obtain ⟨d, U, le, ⟨b, n, s, pos, mem, gen⟩, x, l, max, forced⟩ := cover _ (le_toX w)
  have dim := N.dim_le (E.map.pair (S.map.pair S'.map)) (Hyper.pair_mem E S S' hE (plane (.inl rfl)) (plane (.inr rfl))) pos mem gen
  obtain ⟨v, l₁, rfl⟩ := N.toX.exists_ge l
  obtain ⟨y, l', max'⟩ := v.exists_isMax
  rw [max.eq_of_le (N.toX.pt_mono l')] at forced
  have mem {τ : Type} [Fintype τ] (w : N.V.Point) (c : τ → k) (a : τ → D.R.M.A) : ∑ i, c i • a i ∈ (D.proj.pt (N.i.pt w)).ideal ↔ ∑ i, c i • j.alg (a i) ∈ w.ideal := by
    simp only [← map_smul j.alg, ← map_sum j.alg]; exact mem_proj
  refine ⟨y, l₁.trans l', max', U, by omega, fun x max same ξ bad => forced _ _ _ (over_pt y) (le_toX x) (N.toX.isMax_pt max) (over_pt x)
    (fun c => (mem x c η).trans ((same c).trans (mem y c η).symm)) ξ
    (Hyper.critical_of_fields (Covering.Smooth.out (C := covering D.R) _ ((covering_Z D.R).ge (.inr ⟨_, 𝒦.core_subset _ (mem_core x), over_pt x⟩))) fun δ => ?_)⟩
  simpa only [map_sum δ, δ.map_smul] using (mem x ξ _).2 (bad δ)

theorem exists_section (det : D.R.Detects N.x) : ∃ γ ∈ D.lattice, ∀ j : ℕ,
    (∀ w, D.proj.deg γ + (j + 1) • D.ω ∈ (N.i.pt w).cone ∧ D.proj.deg D.e + j • D.ω ∈ (N.i.pt w).cone) →
    ∃ F ∈ D.W.deg ((j + 1) • D.ω), F ∈ N.z.ideal ∧ ∀ P, N.z ≤ P → IsMax P → ∀ b ∉ P.ideal, b * F ∉ P.ideal * N.z.ideal := by
  obtain ⟨γ, lat, r, π, hπ, h⟩ := N.exists_coefficients det
  refine ⟨-γ, neg_mem lat, fun j free => ?_⟩
  obtain ⟨A, B, dA, dB, h⟩ := h _ _ (fun w => N.i.mem_cone (free w).1) (fun w => N.i.mem_cone (free w).2)
    (Set.pair_subset (N.mem_plane (neg_mem lat) _) (N.mem_plane D.e_mem _))
  have zπ l : D.proj.ring (π l) ∈ N.z.ideal := (N.graph.lies _).2 (hπ l).2
  choose A' dA eA using show ∀ l, ∃ a ∈ D.W.deg (D.proj.deg (-γ) + (j + 1) • D.ω), N.i.ring a = A l from dA
  choose B' dB eB using show ∀ l, ∃ a ∈ D.W.deg (D.proj.deg D.e + j • D.ω), N.i.ring a = B l from dB
  refine ⟨∑ l, A' l * D.proj.ring (π l) + ∑ l, B' l * D.eqn l,
    add_mem (sum_mem fun l _ => D.W.mul_mem (dA l) (D.proj.map_mem (hπ l).1) (by rw [map_neg]; abel)) (sum_mem fun l _ => D.W.mul_mem (dB l) (D.eqn_mem l) (by module)),
    add_mem (sum_mem fun l _ => Ideal.mul_mem_left _ _ (zπ l)) (sum_mem fun l _ => Ideal.mul_mem_left _ _ (N.graph.eqn l)), fun P le _ b nb z => ?_⟩
  obtain ⟨w, rfl⟩ := (range_pt_cut D.W N.z.ideal).ge le
  obtain ⟨zB, zA⟩ := singular (fun l => le (zπ l)) (fun l => le (N.graph.eqn l)) ((lies _ _).not.2 (s_notMem (mem_core w) (over_pt w))) nb (Ideal.mul_mono_right le z)
  obtain ⟨δ, n⟩ := h w fun l => eB l ▸ mem_pt.1 (zB l)
  exact n (by simpa only [map_sum, map_mul, eA] using mem_pt.1 (zA δ))

end Target
end Datum
end ArthurParameters.Cut
