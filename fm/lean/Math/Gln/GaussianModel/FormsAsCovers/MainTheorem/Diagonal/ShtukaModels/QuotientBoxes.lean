import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.AlmostInvariantSets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TorusRationalValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ThinSets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SmallSystemsOnRays

noncomputable section

namespace FormsAsCovers.Summit.Source

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True
open Grand.Variety hiding Term
open Grand.Volume (single Apt)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

variable {d : ℕ} (W : Source d) {δ ε : ℝ}

def pieces : Filter W.Piece := .ofCountableInter {U | ∃ S : Set (Set W.Term), S.Countable ∧ ∀ B : W.Piece, B.Narrows S → B ∈ U} (fun 𝒰 c h => by
  choose! S n k using h
  exact ⟨_, c.biUnion n, fun B h U m => k m B (h.mono (subset_biUnion_of_mem (u := @S) m))⟩) fun _ _ h l => h.imp fun _ => .imp_right fun h B n => l (h B n)

instance : CountableInterFilter W.pieces := countableInter_ofCountableInter ..

theorem pieces_narrows {S : Set (Set W.Term)} (c : S.Countable) : ∀ᶠ B in W.pieces, B.Narrows S := ⟨S, c, fun _ => id⟩

theorem exists_tiny_mult (q : 0 < δ) : ∃ w, ∃ v > 0, 1 ≤ w ∧ W.𝓢.counter.HasMult w v ∧ ∀ᶠ i in late, W.𝓚.smallness.TinySet δ (w i) := by
  choose X a b c using fun j => W.𝓚.exists_box W.𝓢 j (W.R j).polytope (W.R j).nonneg
  obtain ⟨t, tiny, (t0 : 0 < t)⟩ := ((W.𝓚.bounded_family b δ q).and eventually_mem_nhdsWithin).exists
  have (i : ℕ) : ∃ w, Volume.Rep W.k (W.φ.along t (W.𝓚.family X) i) w ∧ 1 ∈ w := by
    rw [show W.φ.along t (W.𝓚.family X) i = ∏ j, W.φ.along t (Count.sysMap (W.𝓚.emb j) ∘ X j) i by simp [Compositum.family, Compositum.prod_apply]]
    exact Finset.prod_induction _ (fun Y => ∃ w, Volume.Rep W.k Y w ∧ 1 ∈ w) (fun _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => (Robustness.Bridge.rep_tens a b).imp fun _ =>
      .imp_right fun e => e.ge (by simpa using mul_mem_tens (Finset.mem_coe.2 x) (Finset.mem_coe.2 y))) ⟨1, .one, by simp⟩
        fun j _ => let ⟨V, r, o, _⟩ := c j t t0; ⟨_, r i, Finset.one_subset.1 (o i)⟩
  choose w r o using this
  refine ⟨w, (t : ℝ) ^ d, by positivity, (Finset.one_subset.2 <| o ·), fun Λ p => ?_, Eventually.mono tiny fun i h => ⟨_, _, r i, o i, le_rfl, h⟩⟩
  rw [W.𝓢.tail_eq r (Finset.one_subset.2 <| o ·) p, W.𝓚.along_family t0, W.𝓚.hull_family W.𝓢 W.dim (fun j => (W.R j).polytope.ratCast_smul t0.le)
    (fun j => smul_nonneg (by positivity) (W.R j).nonneg) (fun j => by rw [Volume.points_smul t0]; exact a j t t0) p.le]
  simp only [show ∀ j, Powers.lift j ((t : ℝ) • (W.R j).Q) = (t : ℝ) • Powers.lift j (W.R j).Q from fun _ => rfl, ← Finset.smul_sum]
  rw [Volume.vol_smul _ (IsPolytope.sum fun j _ => isPolytope_lift (𝓕 := W.𝓕) (j := j) (W.R j).polytope).toric, W.𝓚.vol_ruler, mul_one]

def Clears (ε : ℝ) (N M : Set (Op W.Ω)) : Prop := ∃ σ y : Op W.Ω, IsUnit σ ∧ ‖y‖ ≤ ε ∧ ∀ s ∈ insert 1 N, ev s * od σ ∈ span W.Kᵐᵒᵖ (od '' M) ⊔ ideal W.K y

theorem exists_clears (q : 0 < δ) (p : 0 < ε) : ∃ w : ℕ → Set (Op W.Ω), (∀ᶠ i in late, W.𝓚.smallness.TinySet δ (w i)) ∧ ∃ η > 0, ∀ N, W.𝓚.smallness.TinySet η N →
    ∃ P : ℕ → Set (Op W.Ω), (∀ δ > 0, ∀ᶠ i in late, W.𝓚.smallness.TinySet δ (P i)) ∧ ∀ᶠ i in late, ∃ g : Laurent.Sym, W.Clears ε N ((g • ·) '' tens (w i) (P i)) := by
  obtain ⟨w, v, pos, one, mult, tiny⟩ := W.exists_tiny_mult q
  obtain ⟨θ, θ0, move⟩ := Volume.exists_move (K := W.K) (F := Op W.Ω) (𝒰 := late) p
  obtain ⟨η, z, near⟩ := W.𝓢.exists_tiny ((W.𝓢.counter.tendsto_small.1 tendsto_id).2 w (v + v) (by positivity) (θ / 4) (by positivity))
  refine ⟨(w ·), tiny, η, z, fun R ⟨X, N, r, o, sub, t⟩ => ?_⟩
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul (fun _ => N) w
  replace near := near (fun _ => N) (fun _ => Finset.one_subset.2 o) (.of_forall fun _ => ⟨X, N, r, o, le_rfl, t⟩) g a.symm
  obtain ⟨Y, κ, P, r, o', neg, reads⟩ := W.𝓢.exists_base ![w, (g • fun _ => N) * w ⊔ w, g • fun _ => N]
  have b : Apt (g • fun _ => N) P := (reads 2).apart
  refine ⟨(P ·), fun δ q => Eventually.mono (neg δ q) fun i h => ⟨_, _, r i, Finset.one_subset.1 (o' i), le_rfl, h⟩,
    (move _ (g • fun _ => N) _ _ P κ v v mult mult pos (one.trans (Volume.le_mul_of_one o' _)) (by simp [a, b]) (reads 0) (reads 0) (reads 1) ?_).mono
      fun i ⟨σ, _, u, sep, y, l, le⟩ => ?_⟩
  · rw [a.commute.eq, sup_eq_left.2 (Volume.le_mul_of_one (Volume.one_le_copy (fun _ => Finset.one_subset.2 o) g) _)]
    dsimp only [id] at near; nlinarith [mult (v + v) (by positivity), min_le_left v (v + v), mul_pos θ0 pos]
  obtain ⟨γ, x, e⟩ := exists_tens (S := w i) ((reads 0).apart.1 i)
  have ap : ((↑) : N → Op W.Ω) ⫫ (g i)⁻¹ • ((↑) : ↥(insert σ (w i * P i)) → Op W.Ω) := by
    simpa using Apart.smul (g i)⁻¹ (x := g i • ((↑) : N → Op W.Ω)) (pi_apart.2 fun s => (pi_apart.2 fun t : ↥(insert σ (w i * P i)) => Apart.symm <|
      (Finset.mem_insert.1 t.2).elim (fun e => sep _ (Finset.smul_mem_smul_finset s.2) t (by simp [e])) ((a.symm.mul b.symm).symm.1 i _ (Finset.smul_mem_smul_finset s.2) t)).symm)
  obtain ⟨α, β, -, off, l₁, l₂⟩ := exists_place ((↑) : N → Op W.Ω) ((↑) : ↥(insert σ (w i * P i)) → Op W.Ω) countable_empty
  obtain ⟨f, f₁, f₂⟩ := ap.exists_glue (g := β) (h := β * α * g i) (by simpa [mul_smul] using off.smul β)
  replace f₁ (s m) : f • s = ev s := (congrFun (f₁.trans l₁) ⟨s, m⟩).trans (move_apply ..)
  replace f₂ (s m) : f • (g i)⁻¹ • s = od s := (congrFun (f₂.trans (.trans (by simp [mul_smul]) l₂)) ⟨s, m⟩).trans (move_apply ..)
  refine ⟨γ⁻¹, σ, (f * (g i)⁻¹) • y, u, by simpa, fun s m => ?_⟩
  replace m : s ∈ N := insert_subset o sub m
  obtain ⟨t, k, dvd⟩ := mem_sup_ideal.1 (le (subset_span (Finset.mul_mem_mul (Finset.smul_mem_smul_finset m) (Finset.mem_singleton_self σ))))
  refine mem_sup_ideal.2 ⟨_, Submodule.span_mono (image_subset_iff.2 fun t k => ?_) (copy_mem_span (f * (g i)⁻¹) k),
    by simpa [mul_smul, f₁ s m, f₂ σ, smul_sub] using map_dvd (MulSemiringAction.toRingHom _ (Op W.Ω) (f * (g i)⁻¹)) dvd⟩
  refine ⟨t, ?_, ((mul_smul ..).trans (f₂ t (Finset.mem_insert_of_mem k))).symm⟩
  obtain ⟨a, m, b, n, rfl⟩ := Finset.mem_mul.1 k
  exact ⟨_, mul_mem_tens m n, by simp [← x a m, ← e b n]⟩

theorem isUnit_unit (ψ i) : IsUnit (W.𝓚.unit ψ i) := by
  simp only [Compositum.unit, Compositum.word, Pi.list_prod_apply, List.map_map]
  exact List.prod_isUnit (List.forall_mem_map.2 fun j _ => ((((W.𝓕 j).u (ψ j) i).rep.isUnit).map Volume.ofMap).map (W.𝓚.op j))

theorem isUnit_units (ψ) : IsUnit (W.𝓚.units (.id _) ψ) := by
  by_cases e : ψ = 0 <;> simp [Compositum.units, e, Pi.isUnit_iff, isUnit_unit]

def ratio (j : ℕ) (φ : W.E) : W.F := W.x φ * emb _ W.F (W.𝓚.unit (-φ) j)

theorem exists_box {B : Type} [OpField B] [Consts B W.F] [Serves B W.F] (const : range (emb W.K W.F) ⊆ range (emb B W.F)) {V₀ : Submodule ℚ W.E}
    (base : ∀ ρ ∈ V₀, W.x ρ ∈ range (emb B W.F) ∧ ∃ u : (ℕ → Op W.Ω)ˣ, W.monos.Mono ρ u ∧ ∀ j, emb _ W.F (u⁻¹.1 j) ∈ range (emb B W.F)) (q : 0 < δ) (p : 0 < ε)
    {V : Submodule ℚ W.E} {t : Set W.Term} (thin : W.Thin (δ / 3) t) (mem : ∀ p ∈ t, p.1 ∈ V) : ∃ S : Finset W.E, S.Nonempty ∧ ↑S ⊆ (V : Set W.E) ∧ InjOn V₀.mkQ S ∧
      ∀ᶠ j in late, ∃ M, W.𝓚.smallness.TinySet δ M ∧ ∃ Q : Finset W.F, Q.card ≤ 2 * S.card ∧
        Under B ε (tens (term W.x '' t) (W.ratio j '' S)) (tens Q (emb _ W.F '' M)) := by
  classical
  lift t to Finset W.Term using thin.1
  let π := V₀.mkQ.submoduleMap V
  obtain ⟨s, sec⟩ := (V₀.mkQ.submoduleMap_surjective V).hasRightInverse
  replace sec (φ) : V₀.mkQ (s φ) = φ := congrArg Subtype.val (sec φ)
  have inj : Function.Injective fun φ => (s φ).1 := fun a b e => Subtype.ext ((sec a).symm.trans ((congrArg _ e).trans (sec b)))
  obtain ⟨S, S', pos, card, sum⟩ := Cover.Model.exists_folner (.image (fun p : t => π ⟨_, mem p p.2⟩) .univ) one_lt_two
  let θ (a : t × S) := π ⟨_, mem a.1 a.1.2⟩ + a.2
  choose scalar u mono inv using fun a : t × S => base (a.1.1.1 + s a.2 - s (θ a)) (V₀.ker_mkQ.le (by rw [LinearMap.mem_ker, map_sub, map_add, sec, sec]; exact sub_self _))
  let v (a : t × S) := (W.isUnit_units a.1.1.1).unit
  let b (a : t × S) (j) := od (ev ((v a)⁻¹.1 j)) * ev ((W.𝓚.unit (s (θ a)) * W.𝓚.unit (-s a.2) * u a) j)
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt p (Fintype.card (t × S))
  obtain ⟨w, tiny, η, z, clears⟩ := W.exists_clears (δ := δ / 3 / 3) (by positivity) γ0
  obtain ⟨κ, z, brackets⟩ := W.exists_tiny_of_sub z
  have moved {ψ a} (h : W.monos.Mono ψ a) (J) : W.monos.Mono ψ (QuaternionForms.move J <| a ·) := W.monos.copy h _
  refine ⟨S.image (s · |>.1), (Finset.card_pos.1 (mod_cast pos)).image _, Finset.forall_mem_image.2 fun φ _ => (s φ).2,
    by rw [Finset.coe_image]; exact .image_of_comp (by simp [InjOn, -Submodule.mkQ_apply, sec]), ?_⟩
  filter_upwards [thin.2, brackets 1 (by obtain ⟨w, _, -, o, -, h⟩ := W.exists_tiny_mult z; exact h.mono fun i => .subset (o i)) b fun a => by
    have e : (fun j => od (ev ((v a).1 j))) * (fun j => od (ev ((v a)⁻¹.1 j))) = 1 := funext fun j => by simp only [Pi.mul_apply, ← map_mul]; rw [← Pi.mul_apply, Units.mul_inv]; simp
    have e' : (fun j => od (ev ((v a)⁻¹.1 j))) * (fun j => od (ev ((v a).1 j))) = 1 := funext fun j => by simp only [Pi.mul_apply, ← map_mul]; rw [← Pi.mul_apply, Units.inv_mul]; simp
    have := (W.monos.sub (b := fun j => od (ev ((v a).1 j))) (moved (W.monos.mul (W.monos.mul (W.𝓚.mono_unit W.𝓢 (s (θ a))) (W.𝓚.mono_unit W.𝓢 (-s a.2))) (mono a)) TestsBoundedBy.even)
      (by convert! moved (moved (W.𝓚.mono_units W.𝓢 (.id _) a.1.1.1) TestsBoundedBy.even) TestsBoundedBy.odd using 1; simp; abel)).unit_mul e
    rwa [← map_mul, ← map_mul, e', map_one] at this] with j main neg
  obtain ⟨P, neg, h⟩ := clears _ neg
  obtain ⟨i, ⟨g, σ, y, unit, l, h⟩, x₁, x₂⟩ := (h.and (tiny.and (neg (δ / 3 / 3) (by positivity)))).exists
  have tiny := (x₁.tens x₂).copy g
  generalize (g • ·) '' tens (w i) (P i) = M at h tiny
  let f := emb (Op W.Ω) W.F
  let r (φ) := W.x (s φ) * f (W.isUnit_unit (s φ) j).unit⁻¹.1
  let m (p : W.Term) := ev (W.𝓚.units (.id _) p.1 j) * od p.2
  obtain ⟨Y, dvd, rank⟩ := exists_dvd_all .univ fun a : t × S => ev (ev (r (θ a)) * od (f (m a.1))) * f y
  refine ⟨_, main.tens tiny, S'.image r, Finset.card_image_le.trans (by rw [Finset.card_image_of_injective _ inj]; exact_mod_cast card), ?_⟩
  rw [image_tens]
  refine (under_comm (toFinite _) (toFinite _)).left (((under_of_span subset_span).tens (under_move (toFinite _).countable TestsBoundedBy.odd).1 |>.mono (add_zero _).le).left
    ((under_move (finite_tens (toFinite _) (toFinite _)).countable TestsBoundedBy.even).1.left (.right ⟨od (f σ), Y, (unit.map f).map od, ?_, ?_⟩
      (under_assoc (toFinite _) (toFinite _) (tiny.finite.image _)))))
  · exact rank.trans ((Finset.sum_le_card_nsmul _ _ γ fun _ _ => by grw [rank_mul_le_right, f.rank_map, l]).trans (by simpa using small.le))
  rintro _ ⟨_, k, rfl⟩
  obtain ⟨_, ⟨φ, k₁, rfl⟩, _, ⟨_, ⟨p, k₂, rfl⟩, rfl⟩, rfl⟩ := mem_tens.1 k
  obtain ⟨φ, k₃, rfl⟩ := Finset.mem_image.1 k₁
  let a : t × S := (⟨p, k₂⟩, ⟨φ, k₃⟩)
  obtain ⟨⟨c, sp, near⟩, ⟨c₁, e₁⟩, c₂, e₂⟩ := And.intro (mem_sup_ideal.1 (h _ (.inr ⟨a, rfl⟩))) (And.intro (scalar a) (inv a j))
  refine ⟨ev (ev (r (θ a)) * od (f (m p))) * f c * emb B W.F (c₁ * ev (ev c₂)), Submodule.smul_mem _ (MulOpposite.op _) (Submodule.span_induction
    (forall_mem_image.2 fun z k => subset_span (mem_of_eq_of_mem (by simp [θ, a]) (mul_mem_tens (mul_mem_tens (Finset.mem_image_of_mem r (sum _ (Finset.mem_image_of_mem _
      (Finset.mem_univ a.1)) _ k₃)) (mem_image_of_mem f (mem_image_of_mem m k₂))) (mem_image_of_mem f k)))) (by simp)
    (fun _ _ _ _ x y => by rw [map_add, mul_add]; exact add_mem x y) (fun t z _ x => ?_) sp), (((dvd a (by simp)).trans (mul_dvd_mul_left _ (map_dvd f near))).mul_right
      (emb B W.F (c₁ * ev (ev c₂)))).trans (dvd_of_eq ?_)⟩
  · obtain ⟨t', e⟩ := const ⟨t.unop, rfl⟩
    rw [smul_eq, map_mul f z, show f (emb _ _ t.unop) = _ from (W.scalars.adjoins.1 _).trans e.symm, ← mul_assoc]; exact Submodule.smul_mem _ (MulOpposite.op t') x
  rw [map_sub, mul_sub, sub_mul, sub_left_inj, map_mul f _ (od σ), show f (ev (b a j)) = ev (f (b a j)) from hom_move .., show f (od σ) = od _ from hom_move .., ← mul_assoc,
    ← map_mul ev, (commute_evenEmbedding_oddEmbedding ..).eq, mul_assoc, map_mul (emb B W.F), e₁]
  have fix (ψ) : ev (W.x ψ) = W.x ψ ∧ od (W.x ψ) = W.x ψ := ⟨W.scalars.scalar .., W.scalars.scalar ..⟩
  have comm (ψ z) : Commute (W.x ψ) z := (Apart.of_fixed (W.scalars.scalar · ψ)).commute
  have key : ev (W.isUnit_unit (s (θ a)) j).unit⁻¹.1 * od (m p) * b a j * ev ((u a)⁻¹.1 j) = ev (W.𝓚.unit (-s φ) j) * od (od p.2) := by
    simp only [b, m]
    rw [← mul_assoc, mul_assoc _ (od _) (od _), ← map_mul od, (commute_evenEmbedding_oddEmbedding _ p.2).eq, mul_assoc (od p.2), ← map_mul ev,
      show W.𝓚.units _ p.1 j * _ = 1 from congrFun (v a).mul_inv j, map_one, mul_one, (commute_evenEmbedding_oddEmbedding ..).eq, (commute_evenEmbedding_oddEmbedding _ (od p.2)).eq]
    simp only [mul_assoc, ← map_mul ev, Pi.mul_apply, show (u a).1 j * (u a)⁻¹.1 j = 1 from congrFun (u a).mul_inv j, mul_one]
    rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
  refine congrArg _ (.trans (b := W.x (s (θ a)) * W.x (p.1 + s φ - s (θ a)) * ev (f (ev (W.𝓚.unit (-s φ) j) * od (od p.2)))) ?_ ?_)
  · rw [← key, ← (comm _ (ev _)).left_comm, (comm (s (θ a)) _).eq]; simp [r, fix, e₂, mul_assoc, f, a]
  rw [← AddChar.map_add_eq_mul, add_sub_cancel, AddChar.map_add_eq_mul]
  show _ = ev (ev _ * od (od _))
  simp only [ratio, term, map_mul, fix, ← (comm p.1 _).left_comm]; simp [f, mul_assoc]

end FormsAsCovers.Summit.Source
