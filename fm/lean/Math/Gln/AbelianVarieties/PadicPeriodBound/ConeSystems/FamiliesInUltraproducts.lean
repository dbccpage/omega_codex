import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open ValLat
variable {𝒰 : Ultrafilter ℕ} {T T' : ℕ → Type} [∀ j, RkLat (T j)] [∀ j, RkLat (T' j)] {N N' NF NF' : Type} [RkLat N] [RkLat N']
  [RkLat NF] [RkLat NF'] (U : RkLat.IsUltra 𝒰 T N) (U' : RkLat.IsUltra 𝒰 T' N')
theorem cls_near {x y} (h : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), rel (x j) (y j) ≤ ε) : U.cls x ≤ U.cls y :=
  le_of_rel (le_of_forall_pos_le_add fun ε e => (le_of_tendsto (U.tendsto_rel x y) (h ε e)).trans_eq (zero_add _).symm)
theorem anti (x : ∀ j, Fil (T j)) : Antitone fun c => U.cls fun j => (x j).step c :=
  fun _ _ h => OrderHomClass.mono U.cls fun j => (x j).anti h
theorem rep_d (hU : (𝒰 : Filter ℕ) ≤ atTop) {D : ∀ j, Set (T j)} (h : ∀ j, cl (D j) = Set.univ) (z : N) : ∃ x, U.cls x = z ∧ ∀ j, x j ∈ D j := by
  obtain ⟨y, rfl⟩ := U.surj z
  choose x hx hd using fun j => ((h j).ge (Set.mem_univ (y j))) (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, (eq_of_d1 (tendsto_nhds_unique (U.tendsto_d1 y x) ?_)).symm, hx⟩
  exact squeeze_zero (fun _ => d1_nonneg _ _) (fun j => (hd j).le) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU)
theorem fil_ext {M M' : Type*} [RkLat M] [RkLat M'] (f g : LengthPreservingMonotoneMap M M') (h : ∀ x, f.f x ≤ g.f x) (y) : f.fil y = g.fil y :=
  Fil.ext (funext fun _ => eq_of_le_of_val_le (h _) ((g.hv _).trans (f.hv _).symm).le)
theorem lim_eq {M : Type*} [RkLat M] (f : LengthPreservingMonotoneMap N M) (f' : LengthPreservingMonotoneMap N' M) {x y} (hx : Fil.UniformlySquareIntegrable 𝒰 x) (hy : Fil.UniformlySquareIntegrable 𝒰 y)
    (h : ∀ c c', c' < c → f.f (U.cls fun j => (x j).step c) ≤ f'.f (U'.cls fun j => (y j).step c'))
    (v : ∀ c, val (U'.cls fun j => (y j).step c) ≤ val (U.cls fun j => (x j).step c)) : f.fil (U.lim x) = f'.fil (U'.lim y) := by
  refine Fil.ext (funext fun a => eq_of_le_of_val_le ?_ ?_) <;> rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, U.lim_step hx, U'.lim_step hy]
  · rw [map_biInf f'.f.monotone f'.hv (anti U' y)]
    exact le_iInf₂ fun c (l : c < a) => (f.f.monotone (iInf₂_le ((c + a) / 2) (show _ < a by linarith))).trans (h _ _ (by linarith))
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    rw [f.hv, f'.hv, iInf_subtype', iInf_subtype']
    refine (RkLat.isGLB_val_iInf (Antitone.directed_ge fun (c : Set.Iio a) _ l => anti U x l)).2 ?_
    rintro _ ⟨c, rfl⟩
    exact (val_mono (iInf_le _ c)).trans (v c)
theorem lim_mem (g : Grad 𝒰 T) {x} (hx : Fil.UniformlySquareIntegrable 𝒰 x) {C} (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ c, (x j).step c ∈ g.Low C j) :
    U.lim x ∈ St (g.K U) := fun a => by
  rw [U.lim_step hx]
  exact biInf_mem (g.top U) fun c => subset_cl _ ⟨_, C, rfl, h.mono fun _ k => k c⟩

def Gd {L L' : Type} [RkLat L] [RkLat L'] (C : ℝ) (f : L →o L') : Prop :=
  (∀ a c, c ≤ a → val (f a) - val (f c) ≤ C * (val a - val c)) ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥
open Classical in
def mL {L L' : Type} [RkLat L] [RkLat L'] (C : ℝ) (f : L →o L') (x : Fil L) : Fil L' :=
  if h : Gd C f then Fil.mapLip f C h.1 h.2.1 h.2.2 x else 0
theorem lim_lip {C} {f : ∀ j, T j →o T' j} (h : ∀ᶠ j in (𝒰 : Filter ℕ), Gd C (f j)) (F : LengthPreservingMonotoneMap N N')
    (e : ∀ x, F.f (U.cls x) = U'.cls fun j => f j (x j)) {x y} (hx : Fil.UniformlySquareIntegrable 𝒰 x)
    (s : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ c, (y j).step c = f j ((x j).step c)) : Fil.UniformlySquareIntegrable 𝒰 y ∧ U'.lim y = F.fil (U.lim x) := by
  have hy : Fil.UniformlySquareIntegrable 𝒰 y := fun ε e => (hx (ε / (√C + 1)) (by positivity)).imp fun a k => by
    filter_upwards [h, k, s] with j h k s
    have d := Fil.dist_mapLip_le (f j) C h.1 h.2.1 h.2.2 (x j) ((x j).clip a)
    rw [show Fil.mapLip _ _ _ _ _ (x j) = y j from Fil.ext (funext fun c => (s c).symm),
      show Fil.mapLip _ _ _ _ _ ((x j).clip a) = (y j).clip a from Fil.ext (funext fun c => by
        simp only [Fil.mapLip_step, Fil.step_clip_eq_ite, apply_ite (f j), h.2.1, h.2.2, s])] at d
    rw [le_div_iff₀ (by positivity)] at k
    nlinarith [dist_nonneg (x := x j) (y := (x j).clip a)]
  refine ⟨hy, Fil.ext (funext fun a => ?_)⟩
  rw [LengthPreservingMonotoneMap.fil_step, U.lim_step hx, U'.lim_step hy, map_biInf F.f.monotone F.hv (anti U x)]
  exact iInf_congr fun c => iInf_congr fun _ => (U'.cls_congr (s.mono fun _ k => k c)).trans (e _).symm

variable {P : ℕ → Type} [∀ j, Fintype (P j)] [∀ j, Nonempty (P j)] (UF : RkLat.IsUltra 𝒰 (MeanLengthFamily P T) NF) (UF' : RkLat.IsUltra 𝒰 (MeanLengthFamily P T') NF')
def InF (g : Grad 𝒰 T) (y : (∀ j, P j) → Fil N) : Prop :=
  (∃ x, Rep U x y) ∧ (∀ p, y p ∈ St (g.K U)) ∧ famL U UF y ∈ St ((g.fam P).K UF)
theorem exists_phi (hU : (𝒰 : Filter ℕ) ≤ atTop) (g : Grad 𝒰 T) :
    ∃ φ : FamSys (∀ j, P j) (St (g.K U)) (Fil NF), φ.In = InF U UF g ∧ φ.fam = famL U UF := by
  have cn := g.cn U
  have cn' := (g.fam P).cn UF
  have cst : ∀ x, (∃ z, Rep (P := P) U z fun _ => x) ∧ famL U UF (fun _ => x) = (um U UF (diag P T)).fil x := fun x => by
    obtain ⟨z, ui, rfl⟩ := lim_surj U hU x
    obtain ⟨a, b⟩ := ultraproductMap_lim U UF (diag P T) ui
    have r : Rep (P := P) U (fun j _ => z j) fun _ => U.lim z := ⟨a, fun _ => ⟨ui, rfl⟩⟩
    exact ⟨⟨_, r⟩, (r.fam UF).trans b.symm⟩
  let φ : FamSys (∀ j, P j) (St (g.K U)) (Fil NF) :=
    { In := fun y => (∃ x, Rep U x y) ∧ (∀ p, y p ∈ St (g.K U)) ∧ famL U UF y ∈ St ((g.fam P).K UF)
      fam := famL U UF
      const := fun x hx => ⟨(cst x).1, fun _ => hx, by
        rw [(cst x).2]
        refine St_map _ ?_ hx
        rintro _ ⟨z, c, rfl, hz⟩
        exact ⟨_, c, (ultraproductMap_class _ _ _ _).symm, hz.mono fun j a _ => a⟩⟩
      mem := fun _ h => h.2.1
      box := by
        rintro y z ⟨⟨a, ha⟩, y₁, y₂⟩ ⟨⟨b, hb⟩, z₁, z₂⟩
        have e : tf (fun j p => a j p ⊞₂ b j p) = fun j => tf a j ⊞₂ tf b j := funext fun _ => FamT.box_toFil _ _
        obtain ⟨u, l⟩ := UF.lim_box ha.1 hb.1
        have r : Rep U (fun j p => a j p ⊞₂ b j p) fun p => y p ⊞₂ z p := ⟨e ▸ u, fun p => by
          beta_reduce; rw [← (ha.2 p).2, ← (hb.2 p).2]; exact U.lim_box (ha.2 p).1 (hb.2 p).1⟩
        have q : famL U UF (fun p => y p ⊞₂ z p) = famL U UF y ⊞₂ famL U UF z := by
          rw [r.fam UF, ha.fam UF, hb.fam UF, e, l]
        exact ⟨⟨⟨_, r⟩, fun p => cn.2.2 _ (y₁ p) _ (z₁ p), q ▸ cn'.2.2 _ y₂ _ z₂⟩, q⟩
      smul := by
        rintro c y ⟨⟨a, ha⟩, y₁, y₂⟩
        have e : tf (fun j p => c • a j p) = fun j => c • tf a j := funext fun _ => toFil_smul _ _
        obtain ⟨u, l⟩ := UF.lim_smul ha.1 (t := fun _ => c) tendsto_const_nhds
        have r : Rep U (fun j p => c • a j p) fun p => c • y p := ⟨e ▸ u, fun p => by
          beta_reduce; rw [← (ha.2 p).2]; exact U.lim_smul (ha.2 p).1 (t := fun _ => c) tendsto_const_nhds⟩
        have q : famL U UF (fun p => c • y p) = c • famL U UF y := by rw [r.fam UF, ha.fam UF, e, l]
        exact ⟨⟨⟨_, r⟩, fun p => cn.2.1 c _ (y₁ p), q ▸ cn'.2.1 c _ y₂⟩, q⟩
      dist_le := by
        rintro y z c ⟨⟨a, ha⟩, -⟩ ⟨⟨b, hb⟩, -⟩ h
        rw [ha.fam UF, hb.fam UF]; exact ha.dist_le UF hb h
      le_dist := by
        rintro y z c ⟨⟨a, ha⟩, -⟩ ⟨⟨b, hb⟩, -⟩ h
        rw [ha.fam UF, hb.fam UF]; exact ha.le_dist UF hb h
      ip_eq := by
        rintro y z c ⟨⟨a, ha⟩, -⟩ ⟨⟨b, hb⟩, -⟩ h
        rw [ha.fam UF, hb.fam UF]; exact ha.inner_lim_eq_of_forall_inner_eq UF hb h }
  exact ⟨φ, rfl, rfl⟩
theorem mean_le {Q : Type} [Fintype Q] [Nonempty Q] {f : Q → ℝ} {ε} (h : ∀ p, f p ≤ ε) : (weightAux Q).1 * ∑ p, f p ≤ ε := by
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => h p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact (inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)).2 this
theorem rel_fam {Q L : Type} [Fintype Q] [Nonempty Q] [RkLat L] {x y : FamT (weightAux Q) Q L} {ε} (h : ∀ p, rel (x p) (y p) ≤ ε) : rel x y ≤ ε :=
  (FamT.val_sub _ _).trans_le (mean_le h)
theorem fam_map (g : Grad 𝒰 T) (g' : Grad 𝒰 T') (m f : ∀ j, P j → T j →o T' j) {C} (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, Gd C (f j p))
    (le : ∀ j p x, m j p x ≤ f j p x) (nr : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p x, rel (f j p x) (m j p x) ≤ ε)
    (F : (∀ j, P j) → LengthPreservingMonotoneMap N N') (e : ∀ p x, (F p).f (U.cls x) = U'.cls fun j => m j (p j) (x j))
    (lw : ∀ c, ∃ c', ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, ∀ x ∈ g.Low c j, m j p x ∈ g'.Low c' j) :
    ∃ G : LengthPreservingMonotoneMap NF NF', (∀ x, G.f (UF.cls x) = UF'.cls fun j p => m j p (x j p)) ∧ ∀ y, InF U UF g y →
      InF U' UF' g' (fun p => (F p).fil (y p)) ∧ famL U' UF' (fun p => (F p).fil (y p)) = G.fil (famL U UF y) := by
  let f' : ∀ j, MeanLengthFamily P T j →o MeanLengthFamily P T' j := fun j => ⟨fun x p => f j p (x p), fun _ _ l p => (f j p).monotone (l p)⟩
  have h' : ∀ᶠ j in (𝒰 : Filter ℕ), Gd C (f' j) := h.mono fun j k => ⟨fun a c l => by
    rw [FamT.val_sub, FamT.val_sub, mul_left_comm, Finset.mul_sum _ _ C]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => (k p).1 _ _ (l p)) (weightAux _).2.le,
    funext fun p => (k p).2.1, funext fun p => (k p).2.2⟩
  obtain ⟨G, e', -⟩ := UF.exists_map UF' (fun j => f' j) C (h'.mono fun j k => ⟨(f' j).monotone, k.1⟩)
  have e₁ : ∀ p x, (F p).f (U.cls x) = U'.cls fun j => f j (p j) (x j) := fun p x => (e p x).trans (le_antisymm
    (OrderHomClass.mono U'.cls fun j => le j _ _) (cls_near U' fun ε k => (nr ε k).mono fun _ a => a _ _))
  have e₂ : ∀ x, G (UF.cls x) = UF'.cls fun j p => m j p (x j p) := fun x => (e' x).trans (le_antisymm
    (cls_near UF' fun ε k => (nr ε k).mono fun _ a => rel_fam fun p => a _ _) (OrderHomClass.mono UF'.cls fun j p => le j _ _))
  have hv : ∀ z, val (G z) = val z := UF.surj.forall.2 fun x => by
    have w : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, |val (m j p (x j p)) - val (x j p)| < ε := fun ε k => worst fun p => by
      have := ((U'.tendsto_val fun j => m j (p j) (x j (p j))).sub (U.tendsto_val fun j => x j (p j))).abs
      rw [← e, (F p).hv, sub_self, abs_zero] at this
      exact this.eventually_lt_const k
    rw [e₂]
    refine eq_of_forall_dist_le fun ε k => le_of_tendsto ((UF'.tendsto_val _).dist (UF.tendsto_val _)) ((w ε k).mono fun j a => ?_)
    change |(weightAux _).1 * ∑ p, val (m j p (x j p)) - (weightAux _).1 * ∑ p, val (x j p)| ≤ ε
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (weightAux _).2]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (weightAux _).2.le).trans (mean_le fun p => (a p).le)
  let G' : LengthPreservingMonotoneMap NF NF' := ⟨G, hv, by rw [← UF.cls_top, e', ← UF'.cls_top]; exact UF'.cls_congr (h'.mono fun _ k => k.2.1)⟩
  refine ⟨G', e₂, ?_⟩
  rintro y ⟨⟨a, ha⟩, y₁, y₂⟩
  have s : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p c, (mL C (f j p) (a j p)).step c = f j p ((a j p).step c) := h.mono fun j k p c => by
    rw [mL, dif_pos (k p)]; rfl
  obtain ⟨u, l⟩ := lim_lip UF UF' h' G' e' ha.1 (y := tf fun j p => mL C (f j p) (a j p)) (s.mono fun j k c => funext fun p => k p c)
  have r : Rep U' (fun j p => mL C (f j p) (a j p)) fun p => (F p).fil (y p) := ⟨u, fun p => by
    beta_reduce; rw [← (ha.2 p).2]
    exact lim_lip U U' (h.mono fun j k => k (p j)) (F p) (e₁ p) (ha.2 p).1 (s.mono fun j k => k _)⟩
  have q : famL U' UF' (fun p => (F p).fil (y p)) = G'.fil (famL U UF y) := by rw [r.fam UF', ha.fam UF, l]
  refine ⟨⟨⟨_, r⟩, fun p => St_map _ ?_ (y₁ p), q ▸ St_map _ ?_ y₂⟩, q⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    obtain ⟨c', k⟩ := lw c
    exact ⟨_, c', (e _ _).symm, (hz.and k).mono fun j a => a.2 _ _ a.1⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    obtain ⟨c', k⟩ := lw c
    exact ⟨_, c', (e₂ _).symm, (hz.and k).mono fun j a p => a.2 _ _ (a.1 p)⟩
theorem exists_family_map_ultraproduct (g : Grad 𝒰 T) (g' : Grad 𝒰 T') (m : ∀ j, P j → LengthPreservingMonotoneMap (T j) (T' j))
    (lw : ∀ c, ∃ c', ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, ∀ x ∈ g.Low c j, (m j p).f x ∈ g'.Low c' j) :
    ∃ G : LengthPreservingMonotoneMap NF NF', (∀ x, G.f (UF.cls x) = UF'.cls fun j p => (m j p).f (x j p)) ∧ ∀ y, InF U UF g y →
      InF U' UF' g' (fun p => (um U U' fun j => m j (p j)).fil (y p)) ∧
      famL U' UF' (fun p => (um U U' fun j => m j (p j)).fil (y p)) = G.fil (famL U UF y) :=
  fam_map U U' UF UF' g g' (fun j p => (m j p).f) (fun j p => (m j p).f) (C := 1) (.of_forall fun j p => ⟨fun _ _ _ => by
    rw [LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv, one_mul], (m j p).ht, RkLat.eq_bot_of_val (by rw [LengthPreservingMonotoneMap.hv, RkLat.val_bot])⟩) (fun _ _ _ => le_rfl)
    (fun _ k => .of_forall fun _ _ _ => (rel_of_le le_rfl).trans_le k.le) _ (fun _ => ultraproductMap_class _ _ _) lw

end PeriodBoundConeSystems.Ga
