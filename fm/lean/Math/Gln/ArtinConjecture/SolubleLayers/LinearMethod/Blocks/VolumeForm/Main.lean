import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.DeterminantExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.OverconvergentUnit
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {F : Frame K} {Φ : weil K}
  (hp : p ≠ 2) (I : IwasawaVolumeForm K) (B : Bd₀ F)

structure IsVol (c : ℕ) (vol : ∀ A : Fam K, A.Form) : Prop where
  det : ∀ A : Fam K, Near c A.δ → vol A = B.det A.δ
  span : ∀ A : Fam K, Off A.δ → Ideal.span (Set.range (vol A)) = ⊤
  mero : ∀ A : Fam K, ∃ (N : ℕ) (g : Fin N → A.R) (v : Fin N → A.Form), ∀ C (k : Hom A C), AvoidsH2Collisions C.δ →
    Ideal.span (Set.range (k.f ∘ g)) = ⊤ ∧ ∀ i x, k.f (g i) * vol C (k.map ∘ x) = k.f (v i x)

variable {B} {c : ℕ} {vol : ∀ A : Fam K, A.Form} {A C E : Fam K}

theorem IsVol.spread (h : IsVol B c vol) (j : Hom A E) (inj : Injective j.f) (o : AvoidsH2Collisions E.δ) (k : Hom A C) (o' : AvoidsH2Collisions C.δ) {a b x}
    (e : j.f a * vol E (j.map ∘ x) = j.f b) : k.f a * vol C (k.map ∘ x) = k.f b := by
  obtain ⟨N, g, v, m⟩ := h.mero A
  refine cancel (m C k o').1 fun i => ?_
  have : a * v i x = g i * b := inj (by rw [map_mul, map_mul, ← (m E j o).2, ← e, mul_left_comm])
  rw [comp, mul_left_comm, (m C k o').2, ← map_mul, this, map_mul]

theorem IsVol.map (h : IsVol B c vol) (k : Hom A C) (o : AvoidsH2Collisions A.δ) (x) : vol C (k.map ∘ x) = k.f (vol A x) := by
  simpa using h.spread (.refl A) injective_id o k (o.map k.spec k.lin) (a := 1) (b := vol A x) (x := x) (by rw [Hom.map_refl]; exact one_mul _)

include hp

theorem exists_isVol (N : Normal I B Φ) : ∃ c ≥ B.c, ∃ vol, IsVol B c vol := by
  obtain ⟨c, hc, h⟩ := exists_good hp N
  choose U k v G using h
  have (C : Fam K) : ∃ w : C.Form, AvoidsH2Collisions C.δ → ∀ A (l : Hom (U A) C) x, w (l.map ∘ x) = l.f (v A x) := by
    by_cases o : AvoidsH2Collisions C.δ
    swap; exact ⟨0, (absurd · o)⟩
    obtain ⟨w, hw⟩ := (k C).exists_form hp o (v C)
    refine ⟨w, fun _ A l => ?_⟩
    obtain ⟨w', hw'⟩ := l.exists_form hp o (v A)
    obtain ⟨E, a, b, e⟩ : ∃ (E : _) (a : Hom (U E) (U C)) (b : Hom (U E) (U A)), a.trans (k C) = b.trans l := by
      obtain ⟨E, a, b, e⟩ := exists_fibre (k C) l
      exact ⟨E, (k E).trans a, (k E).trans b, Hom.ext fun _ => e _⟩
    have nat A (b : Hom (U E) (U A)) x : v A (b.map ∘ x) = b.f (v E x) := by
      obtain ⟨D, j, inj, n⟩ := (G A).thick
      exact inj (by rw [← (G A).det j n, Hom.map_map, (G E).det _ n]; rfl)
    rwa [show w = w' from alt_ext ((b.trans l).span hp o) fun x => by
      conv_lhs => rw [← e]
      rw [← Hom.map_map, ← Hom.map_map, hw, hw', nat, nat, Hom.trans_f, e]; rfl]
  choose vol h using this
  refine ⟨c, hc, vol, fun A n => ?_, fun A o => ?_, fun A => ?_⟩
  · have o := noH2_of_near n (N.two.trans hc)
    exact alt_ext ((k A).span hp o) fun x => by rw [h A o, (G A).det _ n]
  · exact eq_top_mono (Ideal.span_mono (Set.forall_mem_range.2 fun x => ⟨_, h A o.2 A (k A) x⟩)) ((G A).span (k A) o)
  · obtain ⟨N, g, u, m⟩ := (k A).exists_mero hp (v A)
    exact ⟨N, g, u, fun C l o => m C l _ o fun x => by rw [Hom.map_map, h C o]; rfl⟩

theorem exists_ratio (o : Off A.δ) {v w : A.Form} (hv : Ideal.span (Set.range v) = ⊤) (hw : Ideal.span (Set.range w) = ⊤) :
    ∃ a : A.Rˣ, ∀ x, w x = a * v x := by
  classical
  obtain ⟨N, g, s, d, e, h⟩ := exists_charts hp A.δ
  have top := span_pow (g := g) ((h _ _ _ (.refl _) fun _ => rfl).1.1 o) (Fintype.card (Emb p K))
  have sw x y : v y * w x = w y * v x := cancel (span_pow top 2) fun i => by
    have (v : A.Form) (x : Emb p K → _) := alt_sum v fun σ => e i (x σ)
    simp only [sq, mul_mul_mul_comm (g i ^ _) (g i ^ _), this]; ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Ideal.eq_top_iff_one _).1 hv)
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, w x = a * v x := ⟨t.sum fun y a => a * w y, fun x => by
    rw [← one_mul (w x), ← ht]; simp only [Finsupp.sum_mul, smul_eq_mul, mul_assoc, sw]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := Ideal.span_singleton_eq_top.1
    (eq_top_mono (Ideal.span_le.2 (Set.forall_mem_range.2 fun x => Ideal.mem_span_singleton.2 ⟨_, ha x⟩)) hw)
  exact ⟨a, ha⟩

theorem IsVol.smul_vol_eq_iwasawa_vol (h : IsVol B c vol) (N : Normal I B Φ) {τ : Unr p} (hτ : IsOfFinOrder τ) (V : ∀ A : Fam K, A.R) {c' : ℕ}
    (hV : ∀ A : Fam K, IsTopologicallyNilpotent ((A.δ (recip Φ) : A.R) - algebraMap _ _ τ) →
      (Near c' A.δ → V A = I.vol A.δ (B.h _)) ∧ ∀ C (k : Hom A C), k.f (V A) = V C)
    (nil : IsTopologicallyNilpotent ((A.δ (recip Φ) : A.R) - algebraMap _ _ τ)) (o : AvoidsH2Collisions A.δ) : V A • vol A = I.vol A.δ := by
  obtain ⟨c'', hc, disc⟩ := exists_disc hp (frob_unif N.frob).1 (frob_unif N.frob).2 (B.c + c + c' + 2)
  obtain ⟨D, E, k, j, inj, n, t⟩ : ∃ (D E : Fam K) (_ : Hom D A) (j : Hom D E), Injective j.f ∧ Near c'' E.δ ∧
      IsTopologicallyNilpotent ((D.δ (recip Φ) : D.R) - algebraMap _ _ τ) := by
    obtain ⟨Δ, k, const, n, -⟩ := disc A
    have := nil.map (φ := Circ.regConst) (Circ.continuous_const.subtype_mk _)
    rw [map_sub, ← const _ (.inl rfl)] at this
    exact ⟨_, _, k, toBoundaryRing Δ, Subtype.val_injective, n, this⟩
  refine alt_ext (k.span hp o) fun x => cancel (noEps_of_noH2 o) fun w => ?_
  obtain ⟨v, hv⟩ := I.mero (isGal_of_frob N.frob hτ t) w x
  have o' := noH2_of_near n (by omega)
  have t' := t.map j.cont
  rw [map_sub, j.eq, j.spec.hom.2] at t'
  rw [hv k.spec (noEps_of_noH2 o), ← h.spread j inj o' k o (a := subEps D.δ w * V D) (x := x)]
  · rw [map_mul, map_subEps k.spec, (hV D t).2, mul_assoc]; rfl
  · rw [map_mul, map_subEps j.spec, (hV D t).2, mul_assoc, (hV E t').1 (n.mono (by omega)), h.det E (n.mono (by omega)),
      ← B.eq_mul_det (n.mono (by omega)), hv j.spec (noEps_of_noH2 o')]

theorem bd_of_bd₀ (B : Bd₀ F) : Nonempty (Bd F) := by
  obtain ⟨I⟩ := nonempty_iwasawaVolumeForm K hp
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  obtain ⟨B, N⟩ := exists_normal I (raise B hp (le_max_left _ 2)) hΦ (le_max_right _ _)
  obtain ⟨c, hc, vol, h⟩ := exists_isVol hp I N
  obtain ⟨c', int⟩ := exists_integral hp hΦ c (fun R _ _ _ δ => I.vol δ (B.h δ))
    (fun R S _ _ _ _ _ _ f δ η k g n => I.map_h B N.two k g (n.mono hc)) (fun R _ _ _ δ g n => I.unit_h B N.two g (n.mono hc)) fun A g o => by
      obtain ⟨a, ha⟩ := exists_ratio hp o (h.span A o) (I.span_off g o)
      refine ⟨a, fun C k n => ?_⟩
      have o' := o.2.map k.spec k.lin
      have : I.vol C.δ = k.f a • vol C := alt_ext (k.span hp o') fun x => by
        rw [I.map_vol k.spec g (noEps_of_noH2 o.2) (noEps_of_noH2 o'), ha, map_mul, ← h.map k o.2]; rfl
      simp [this, h.det C n, B.det_h (n.mono hc)]
  refine ⟨raise B hp (c := c + c') (by omega), fun δ => vol ⟨δ⟩, fun {R _ _ _ _ _ δ} (n : Near (c + c') δ) => ?_, fun {R _ _ _ _ _ δ} => h.span ⟨δ⟩,
    fun {R S _ _ _ _ _ _ _ _ _ _ f δ η} k l => h.map (A := ⟨δ⟩) (C := ⟨η⟩) ⟨f, k.hom.cont, l, k.eq⟩, fun δ => ?_, fun {Λ _ _ _ _ _ _ _} ad nu χ => ?_⟩
  · exact (congrArg (· (B.h δ)) (h.det ⟨δ⟩ (n.mono (by omega)))).trans (B.det_h (n.mono (by omega)))
  · obtain ⟨N, g, v, m⟩ := h.mero ⟨δ⟩
    exact ⟨N, g, v, fun {S _ _ _ _ _ f η} k l => m ⟨η⟩ ⟨f, k.hom.cont, l, k.eq⟩⟩
  obtain ⟨τ, u, V, hτ, nil, hV⟩ := int ad nu χ
  obtain ⟨M, z, v, ⟨D, D1, D2, w, hw⟩, coc, rad, val⟩ := I.int ad nu χ
  have t {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (f : Λ →ₐ[Unr p] R) {δ : Kˣ →ₜ* Rˣ} (hf : Continuous f)
      (e : ∀ w, f (χ (weilToGalois w)) = δ (recip w)) : IsTopologicallyNilpotent ((δ (recip Φ) : R) - algebraMap _ _ τ) := by
    simpa only [map_sub, e, f.commutes] using nil.map hf
  refine ⟨M, z, fun i => u⁻¹.1 * v i, ⟨D, D1, D2, u⁻¹ * w, fun i g => by rw [Units.val_mul, mul_assoc, hw, mul_assoc]⟩,
    coc, fun g w => Ideal.radical_mono (Ideal.span_le.2 (Set.forall_mem_range.2 fun i =>
    (Ideal.unit_mul_mem_iff_mem _ u⁻¹.isUnit).1 (Ideal.subset_span (Set.mem_range_self (f := fun i => u⁻¹.1 * v i) i)))) (rad g w),
    fun {R _ _ _} f δ hf e (n : Near (c + c') δ) i d (hd : d (B.h δ) = 1) => ?_, fun {R _ _ _ _ _} f δ hf e o i => ?_⟩ <;>
    rw [← (u.isUnit.map f).mul_right_inj, ← map_mul, Units.mul_inv_cancel_left, (hV R δ (t f hf e)).2.2 f hf e]
  · have n' : Near B.c δ := n.mono (by omega)
    rw [B.eq_mul_det n' d, hd, one_mul, (hV R δ (t f hf e)).1 (n.mono (by omega)), ← B.eq_mul_det n', val f hf e (noEps_of_near (n'.mono N.two))]
  · rw [← val f hf e (noEps_of_noH2 o)]
    exact DFunLike.congr_fun (h.smul_vol_eq_iwasawa_vol (A := ⟨δ⟩) hp I N hτ (fun A => V _ A.δ)
      (fun A t => ⟨(hV _ _ t).1, fun C k => (hV _ _ t).2.1 _ _ _ k.spec⟩) (t f hf e) o) _

end ArtinSoluble.L.Blk.BlockVolumeForm
