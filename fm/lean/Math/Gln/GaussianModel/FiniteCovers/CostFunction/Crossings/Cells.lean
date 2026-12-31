import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Defs
import Gln.GaussianModel.FiniteCovers.Square.GoodPrimes
import Gln.GaussianModel.Foundations.Motives.Reductions.ConstantMaps

noncomputable section
namespace FiniteCoverTheory.Plane.Band.Crossing
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {B : P.Band} (X : B.Crossing) {p : Nat.Primes} {v : L.Place}

section
open Lin.Sub Lin.Map
variable {a : ℝ} {s : Finset (Aut L)} {k k' : Aut L → L.Sub Unit} {x y : Unit → (Loc v a).M}

variable (v a s k) in
def locGraph : (Loc v a).Sub (Unit ⊕ Unit) :=
  s.inf fun τ => (mapAt v a ((ofMat (.snd - .fst)).comp (τ.1.1.prod 1))).preimage (redAt v a (k τ))

theorem rel_locGraph : (locGraph v a s k).Rel x y ↔ ∀ τ ∈ s, y - mapAt v a τ.1.1 x ∈ redAt v a (k τ) := by
  refine mem_finsetInf.trans (forall₂_congr fun τ _ => ?_)
  rw [mapAt, PHom.onMap_comp _ (.ofMat _) ((Aut.neutral τ).prod .one), PHom.onMap_prod _ (Aut.neutral τ) .one, PHom.onMap_one]
  simp [mapAt]

theorem mapAt_mem {τ : Aut L} {K : L.Sub Unit} (h : τ ∈ P.Gate) (o : On P.sites K) : mapAt v a τ.1.1 x ∈ redAt v a K ↔ x ∈ redAt v a K := by
  have f {τ : Aut L} {x} (h : τ ∈ P.Gate) (m : x ∈ redAt v a K) : mapAt v a τ.1.1 x ∈ redAt v a K := by
    rw [← Aut.smul_eq_self (X := K) h.2 (by rwa [compl_compl]), ← Aut.smul_redAt]; exact Lin.Map.mem_image.2 ⟨x, m, rfl⟩
  refine ⟨fun m => ?_, f h⟩
  have := f (inv_mem h) m
  rwa [← Lin.Map.comp_apply, mapAt, mapAt, ← PHom.onMap_comp _ (Aut.neutral _) (Aut.neutral _), show τ⁻¹.1.1.comp τ.1.1 = 1 from τ.1.inv_mul,
    PHom.onMap_one] at this

theorem mem_iff_of_rel (h : ∀ τ ∈ s, τ ∈ P.Gate) (o : ∀ τ, On P.sites (k τ)) (r : (locGraph v a s k).Rel x y) :
    (x ∈ s.inf fun τ => redAt v a (k τ)) ↔ y ∈ s.inf fun τ => redAt v a (k τ) := by
  simp only [mem_finsetInf]; refine forall₂_congr fun τ m => ?_
  rw [← mapAt_mem (h τ m) (o τ), ← add_mem_cancel_left (rel_locGraph.1 r τ m), sub_add_cancel]

theorem relImage_locGraph {U} {g : P.Gates} (c : IsPartition B.ψ s U) (e : ∀ τ ∈ s, ∀ z ∈ U τ, g.1 z = τ) (h : ∀ τ ∈ s, τ ∈ P.Gate)
    (f : Fibred (fun φ => redAt v a (P.K B.w φ)) B.ψ B.w (On P.sitesᶜ ·)) (o : ∀ τ, On P.sites (k τ))
    (l : ∀ τ, redAt v a (B.cell (U τ)) ≤ redAt v a (k τ)) {K} (eq : (s.inf fun τ => redAt v a (k τ)) = K) (N : B.J) :
    redAt v a N.1 ≤ (locGraph v a s k).map .fst ∧ (locGraph v a s k).relImage (redAt v a N.1 ⊔ K) = redAt v a (g • N).1 ⊔ K := by
  have rel {x y} := rel_graph (g := g) (τ := id) c (fun τ m z u _ => e τ m z u) (x := x) (y := y)
  let Γ := N.1.comap .fst ⊓ B.graph g
  have le : redAt v a Γ ≤ locGraph v a s fun τ => B.cell (U τ) := Finset.le_inf fun τ m => image_le_iff.1 <|
    (mapAt_redAt (.comp (.ofMat _) ((Aut.neutral τ).prod .one)) _).trans <| (redAt v a).mono <| image_le_iff.2 fun u n => by
      simpa using rel.1 (mem_iff_rel.1 n.2) τ m
  have iff {x y} (r : (redAt v a Γ).Rel x y) := (f.splits c).inf_eq ▸ mem_iff_of_rel h (fun _ => P.on_K ..) (le r)
  have snd : Γ.map .snd = (g • N).1 := (val_smul g N).symm
  have rN : rk (g • N).1 = rk N.1 := by have := Jets.corank_mul_rank (g • N); rw [rk_smul, Jets.corank_mul_rank] at this; linarith
  have rΓ : rk N.1 + rk B.K ≤ rk (redAt v a Γ) := by
    rw [Spec.rk_eq, ← rk_map_snd_add, snd, rN]; gcongr; intro x m
    rw [← relPreimage_bot]; refine mem_relPreimage.2 ⟨0, zero_mem _, rel_inf.2 ⟨rel_comap_fst.2 (N.ge m), rel.2 fun τ n => sub_mem (zero_mem _) ?_⟩⟩
    refine (B.fibred.splits c).le τ n ?_
    rw [← Aut.smul_eq_self (X := P.K B.w B.ψ) (h τ n).2 (by simp)]; exact Lin.Map.mem_image.2 ⟨x, m, rfl⟩
  have r₁ : rk ((redAt v a Γ).comap .inl) ≤ rk B.K := le_of_le_of_eq (rk_mono fun x m =>
    (iff (y := 0) (by rw [← relPreimage_bot] at m; simpa using m)).2 (zero_mem _)) ((redAt v a).rk_eq _)
  have r₂ : rk ((redAt v a Γ).comap .inr) ≤ rk B.K := le_of_le_of_eq (rk_mono fun x m =>
    (iff (x := 0) (by rw [← relImage_bot] at m; simpa using m)).1 (zero_mem _)) ((redAt v a).rk_eq _)
  have e₁ : (redAt v a Γ).map .fst = redAt v a N.1 := eq_of_le_of_rk_le (map_le_iff.2 ((redAt v a).le_comap inf_le_left))
    (by linarith [rk_map_fst_add (redAt v a Γ), (redAt v a).rk_eq N.1])
  have e₂ : (redAt v a Γ).map .snd = redAt v a (g • N).1 := eq_of_le_of_rk_le (snd ▸ (redAt v a).map_le ..)
    (by linarith [rk_map_snd_add (redAt v a Γ), (redAt v a).rk_eq (g • N).1])
  have up {x y} (r : (redAt v a Γ).Rel x y) : (locGraph v a s k).Rel x y := rel_locGraph.2 fun τ m => l τ (rel_locGraph.1 (le r) τ m)
  subst eq; rw [← e₁, ← e₂]
  refine ⟨fun x m => mem_map_fst.2 ((mem_map_fst.1 m).imp fun _ => up), Lin.Sub.ext fun y => ?_⟩
  simp only [mem_relImage, Lin.Sub.mem_sup, mem_map_fst, mem_map_snd]; constructor
  · rintro ⟨_, ⟨x, ⟨y', r⟩, b, m, rfl⟩, q⟩
    exact ⟨y', ⟨x, r⟩, y - y', (mem_iff_of_rel h o (q.sub (up r))).1 (by rwa [add_sub_cancel_left]), add_sub_cancel ..⟩
  · rintro ⟨y', ⟨x, r⟩, b, m, rfl⟩
    exact ⟨x + 0, ⟨x, ⟨y', r⟩, 0, zero_mem _, rfl⟩, (up r).add (rel_locGraph.2 (by simpa using m))⟩

end

theorem isPartition_shift {ι : Type*} {f : Z → ι} (h : Stepwise f) (ψ : Z → ℝ) (u : Z) : IsPartition ψ h.finite.toFinset fun i => (· * u) ⁻¹' cellOf f i :=
  ⟨fun i => (isOpen_cellOf f i).preimage (by fun_prop), fun _ a _ b n => ((h.isPartition 1).disjoint a b n).preimage _,
    ((measurePreserving_mul_right volume u).quasiMeasurePreserving.ae (h.isPartition 1).ae).mono fun _ k _ => k one_ne_zero⟩

structure At (p : Nat.Primes) (v : L.Place) : Prop where
  low : Fibred (fun φ => X.red p v (P.K B.w φ)) B.ψ B.w (On P.sitesᶜ ·)
  high : Fibred (fun φ => X.red p v (P.K B.w φ)) X.β B.w (On P.sitesᶜ ·)
  le {U : Set Z} : IsOpen U → X.red p v (B.cell U) ≤ X.red p v (P.K B.w (((· * (P.θ (p, v))⁻¹) ⁻¹' U).indicator X.β))

theorem ae_at (m : p ∈ X.S) : ∀ᵐ v ∂placesOver P.D p, X.At p v := by
  obtain ⟨a, -, x⟩ := X.low
  obtain ⟨b, -, y⟩ := X.high
  have two : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos (mod_cast p.2.two_le)
  have lg : 0 < Real.log p := lt_of_lt_of_le (by positivity) two
  filter_upwards [P.ae_fibred (X.good p m), P.ae_at (X.good p m), X.le p m, ae_liesOver P.D p] with v f t l o
  have pos := mul_pos (X.pos p m) o.pos
  refine ⟨f a B.profile B.lt (fun z n => Ioo_subset_Ioo_right (by linarith) (x z n)) _ pos,
    f b X.profile X.probe.lt (fun z n => Ioo_subset_Ioo_right (by linarith) (y z n)) _ pos, fun {U} u => ReductionLE.le ?_ o.regular pos⟩
  have i := (B.fibred.restrict u).profile
  rw [← div_mul_cancel₀ (X.Δ p) lg.ne']
  refine t.crossing 1 i (X.probe.fibred.restrict (u.preimage (by fun_prop))).profile
    (lt_of_le_of_lt (integral_mono i.profile.integrable B.profile.profile.integrable (indicator_le_self' fun z _ => B.profile.nonneg z)) B.lt)
    (div_pos (X.pos p m) lg) fun z n => ?_
  by_cases k : z ∈ U
  · simp only [M_frob, pow_one, indicator_of_mem k, indicator_of_mem (show z * P.θ (p, v) ∈ (· * (P.θ (p, v))⁻¹) ⁻¹' U by simpa)] at n ⊢
    exact l z n
  · simp [k] at n

namespace At
variable {X} (t : X.At p v)
include t

theorem hat_K : X.hat p v B.K = ⊥ := Jets.ext (sup_eq_right.2 (by simpa [cell] using t.le isOpen_univ))

theorem hat_cellwise {N : Z → L.Sub Unit} (n : Stepwise N) (w : ∀ z, P.IsSubspaceOfW (N z)) :
    X.hat p v (cellwise (P.K B.w) B.ψ N) = X.hat p v (cellwise (P.K B.w) X.β fun z => N (z * (P.θ (p, v))⁻¹)) := by
  have q z := on_redAt (v := v) (a := X.Δ p * P.D.ord p v) (w z)
  have c := n.isPartition B.ψ
  have c' := isPartition_shift n X.β (P.θ (p, v))⁻¹
  have l i := t.le (isOpen_cellOf N i)
  simp only [hat, Flag.Map.comp_apply]
  rw [B.fibred.map_cellwise n w (isSpec_redMap ..) t.low q,
    (P.fibred X.profile X.probe.lt (w := B.w)).map_cellwise (n.mul_right _) (fun _ => w _) (isSpec_redMap ..) t.high fun _ => q _]
  simp only [redMap_apply]
  rw [t.low.cellwise_eq_glue (n.comp _) q c (X := fun i => X.red p v i) fun _ _ _ m _ => by rw [eq_of_mem_cellOf m],
    t.high.cellwise_eq_glue ((n.mul_right _).comp _) (fun _ => q _) c' (X := fun i => X.red p v i) fun _ _ _ m _ => congrArg _ (eq_of_mem_cellOf (f := N) m)]
  refine Jets.ext ?_
  rw [val_jet, val_jet, sup_eq_left.2 ((t.high.splits c').le_glue _)]
  refine Eq.trans (congrArg _ ((t.high.splits c').inf_eq.symm.trans (Finset.inf_congr rfl fun i _ => (sup_eq_left.2 (l i)).symm)))
    (((t.low.splits c).glue_sup _ _).trans (Finset.inf_congr rfl fun i _ => sup_eq_left.2 (le_sup_of_le_right (l i))))

theorem rk_hat_cellwise {N : Z → L.Sub Unit} (n : Stepwise N) (w : ∀ z, P.IsSubspaceOfW (N z)) :
    rk (X.hat p v (cellwise (P.K B.w) B.ψ N)) = meanOver X.β fun z => rk (N (z * (P.θ (p, v))⁻¹)) := by
  have q z := on_redAt (v := v) (a := X.Δ p * P.D.ord p v) (w z)
  rw [t.hat_cellwise n w, hat, Flag.Map.comp_apply, rk_jet,
    (P.fibred X.profile X.probe.lt (w := B.w)).map_cellwise (n.mul_right _) (fun _ => w _) (isSpec_redMap ..) t.high fun _ => q _]
  exact (t.high.sh_cellwise ((n.mul_right _).comp _) fun _ => q _).trans (by simp only [Spec.rk_eq])

theorem exists_gate_on_crossing (g : P.Gates) : ∃ f : Flag.Map (Jets (X.red p v X.K)) (Jets (X.red p v X.K)), f.IsEmb ∧
    (∀ N : B.J, X.hat p v (g • N).1 = f (X.hat p v N.1)) ∧
      ∀ g' : P.Gates, (∀ z, g'.1 z = g.1 (z * (P.θ (p, v))⁻¹)) → ∀ N : X.probe.J, X.hat p v (g' • N).1 = f (X.hat p v N.1) := by
  have c' := isPartition_shift g.2.1 X.β (P.θ (p, v))⁻¹
  have h : ∀ τ ∈ g.2.1.finite.toFinset, τ ∈ P.Gate := fun τ m => by obtain ⟨z, rfl⟩ := (Finite.mem_toFinset _).1 m; exact g.2.2 z
  have eq := (t.high.splits c').inf_eq
  have o τ := P.on_K B.w (((· * (P.θ (p, v))⁻¹) ⁻¹' cellOf g.1 τ).indicator X.β)
  have low := relImage_locGraph (g := g) (g.2.1.isPartition B.ψ) (fun _ _ _ => eq_of_mem_cellOf) h t.low o (fun _ => t.le (isOpen_cellOf ..)) eq
  have high (g' : P.Gates) (e : ∀ z, g'.1 z = g.1 (z * (P.θ (p, v))⁻¹)) :=
    relImage_locGraph (B := X.probe) (g := g') c' (fun _ _ z m => (e z).trans (eq_of_mem_cellOf m)) h t.high o (fun _ => le_rfl) eq
  have iff {x y} r := eq ▸ mem_iff_of_rel (x := x) (y := y) h o r
  have zero {x y} (a : x ∈ X.red p v X.K) (b : y ∈ X.red p v X.K) := rel_locGraph.2 fun τ m =>
    sub_mem (Lin.Sub.mem_finsetInf.1 (eq.ge b) τ m) ((mapAt_mem (h τ m) (o τ)).2 (Lin.Sub.mem_finsetInf.1 (eq.ge a) τ m))
  generalize locGraph v _ _ _ = R at low high iff zero
  have r₁ : R.comap .inl = X.red p v X.K := by
    rw [← Lin.Sub.relPreimage_bot]; ext x; simpa using ⟨fun r => (iff r).2 (zero_mem _), fun m => zero m (zero_mem _)⟩
  have r₂ : R.relImage ⊥ = X.red p v X.K := by ext x; simpa using ⟨fun r => (iff r).1 (zero_mem _), zero (zero_mem _)⟩
  have dom : R.map .fst = ⊤ := by simpa using (low ⊤).1
  have r (A : Jets (X.red p v X.K)) : rk (R.relImage A.1) = rk A.1 := by
    rw [rk_relImage, dom, r₁, ← Lin.Sub.relImage_bot, r₂, inf_eq_right.2 A.ge]; simp
  let f (A : Jets (X.red p v X.K)) : Jets (X.red p v X.K) := ⟨R.relImage A.1, r₂.ge.trans (Lin.Sub.relImage_mono le_rfl bot_le)⟩
  have rf A : rk (f A) = rk A := by simp only [Jets.rk_def, sh, excess_of_ge₂ (Jets.ge _)]; rw [← r A]
  refine ⟨.ofRk f (fun _ _ l => Lin.Sub.relImage_mono le_rfl l) (eq_of_le_of_rk_le le_top (rf _).ge) rf, ⟨⟨rf⟩, fun A A' => Jets.ext (Lin.Sub.ext fun y => ?_)⟩,
    fun N => Jets.ext (low N).2.symm, fun g' e N => Jets.ext (high g' e N).2.symm⟩
  change y ∈ R.relImage (A.1 ⊓ A'.1) ↔ y ∈ R.relImage A.1 ∧ y ∈ R.relImage A'.1
  simp only [Lin.Sub.mem_inf, Lin.Sub.mem_relImage]
  exact ⟨fun ⟨x, m, r⟩ => ⟨⟨x, m.1, r⟩, x, m.2, r⟩, fun ⟨⟨x, m, r⟩, x', m', r'⟩ =>
    ⟨x, ⟨m, by simpa using add_mem (A'.ge ((iff (r.sub r')).2 (by simp))) m'⟩, r⟩⟩

end At

variable (m : p ∈ X.S) (g : P.Gates) (N N' : B.J)
include m

theorem span_K (N : L.Sub Unit) : X.span p N B.K = X.share p N := integral_congr_ae ((X.ae_at m).mono fun _ t => by simp [t.hat_K])
theorem share_K : X.share p B.K = 0 := by rw [← span_bot, span_comm, X.span_K m, share_bot]
theorem span_gate_smul : X.span p (g • N).1 (g • N').1 = X.span p N.1 N'.1 := integral_congr_ae <| (X.ae_at m).mono fun _ t => by
  obtain ⟨f, e, h, -⟩ := t.exists_gate_on_crossing g
  simp only [h, ← e.sup, e.rk_eq]
theorem share_gate_smul : X.share p (g • N).1 = X.share p N.1 := X.span_gate_smul m ..
theorem beyond_gate_smul : X.beyond p (g • N).1 (g • N').1 = X.beyond p N.1 N'.1 := by rw [beyond, X.span_gate_smul m, X.share_gate_smul m, beyond]
theorem share_const {N : L.Sub Unit} (w : P.IsSubspaceOfW N) : X.share p (N ⊔ B.K) = rk N :=
  (X.share_eq ..).trans <| integral_eq_const <| (X.ae_at m).mono fun _ t => by
    rw [← B.fibred.cellwise_const, t.rk_hat_cellwise (.const _) fun _ => w, meanOver_const X.mass_mem.1]

end FiniteCoverTheory.Plane.Band.Crossing
