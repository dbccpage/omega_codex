import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.ShuffleProduct
import Gln.ArtinConjecture.AllFields.Chains.KunnethModels
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
open CategoryTheory AlgebraicTopology Simplicial TensorProduct
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.EilenbergZilber
open Ch ArtinSoluble.Z.K Shuffle Models KunnethModels
open FreeAbelianGroup (of)

variable {R X Y Z M N : Type} [CommRing R] {A B C : SimplicialObject (ModuleCat.{0} R)} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section
variable (S : ProductModel₂ ℕ ℕ X) (U : ProductModel₂ ℕ ℕ Y) (m : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] M) (k : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] N)

def Good (x : X) : Prop := Inc (S.p x) ∧ Inc (S.q x)
def Keeps (T : X → Models.Fr Y) : Prop := ∀ x, Good S x → T x ∈ sp (Good U)
def gen (a : MooreTotalModule A) (b : MooreTotalModule B) (x : X) : M := m (face (S.p x) a) (face (S.q x) b)
def Gives (f : M → N) (T : X → Models.Fr Y) : Prop := ∀ x, Good S x → ∀ a b, f (gen S m a b x) = ev (gen U k a b) (T x)

structure Real [DifferentialGrading M] : Prop where
  bd : Keeps S S S.bd
  cone : ∀ x y, Good S x → Good S y → S.p y ⊆ S.p x → S.q y ⊆ S.q x → S.cone (S.hd x) y ∈ sp (Good S)
  map : ∀ f g x, S.p (S.map f g x) = (S.p x).map f ∧ S.q (S.map f g x) = (S.q x).map g
  inj : ∀ x y, S.p x = S.p y → S.q x = S.q y → x = y
  std : ∀ x i j, (S.p x).length = i + 1 → (S.q x).length = j + 1 → ∃ y, S.p y = rg i ∧ S.q y = rg j
  realizationIsDifferentialGraded : IsDifferentialGraded R M
  sect : ∃ σ : M →ₗ[R] MooreTotalModule A ⊗[R] MooreTotalModule B, ∀ x, Good S x → ∀ a b, σ (gen S m a b x) = face (S.p x) a ⊗ₜ face (S.q x) b
  mem : ∀ x, Good S x → ∀ a b, gen S m a b x ∈ DifferentialGrading.X (S.rk x)
  le : ∀ (n : ℤ) (P : AddSubgroup M), (∀ x, Good S x → S.rk x = n → ∀ a b, gen S m a b x ∈ P) → DifferentialGrading.X n ≤ P
  d_gen : Gives S S m m d S.bd

variable {S U m k} {T : X → Models.Fr Y}

theorem Gives.ev {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] {f : F} (h : Gives S U m k f T) {z} (hz : z ∈ sp (Good S)) (a b) :
    f (ev (gen S m a b) z) = ev (gen U k a b) (ev T z) := by
  rw [map_ev f, map_ev (Models.ev _)]; exact ev_congr hz fun x g => h x g a b

variable [DifferentialGrading M] [DifferentialGrading N]

theorem Real.ext (u : Real S m) (f g : M →+ N) (h : ∀ x, Good S x → ∀ a b, f (gen S m a b x) = g (gen S m a b x)) : ∀ z, f z = g z :=
  KunnethModels.ind u.realizationIsDifferentialGraded (fun n _ hz => u.le n (f.eqLocus g) (fun x i _ => h x i) hz) fun _ _ a b => by simp [a, b]

theorem exists_formula (h : Formula S U T) (o : Keeps S U T) (u : Real S m) (v : Real U k) (e : ℕ) (rk : ∀ x, T x ∈ sp fun y => U.rk y = S.rk x + e) :
    ∃ f : M →ₗ[R] N, Gives S U m k f T ∧ Deg e f := by
  classical
  obtain ⟨σ, hσ⟩ := u.sect
  obtain ⟨F, hF⟩ := exists_bilin fun i j => if h : ∃ y, S.p y = rg i ∧ S.q y = rg j then
    ev (fun y => k.compl₁₂ (face (U.p y)) (face (U.q y))) (T h.choose) else 0
  have G : Gives S U m k (lift F ∘ₗ σ) T := fun x hx a b => by
    obtain ⟨f, i, hf⟩ := (inc_cases hx.1).resolve_left (List.ne_nil_of_mem (S.hd_mem x).1)
    obtain ⟨g, j, hg⟩ := (inc_cases hx.2).resolve_left (List.ne_nil_of_mem (S.hd_mem x).2)
    have s := u.std x i j (by simp [hf]) (by simp [hg])
    rw [LinearMap.comp_apply, hσ x hx, lift.tmul, hf, hg, hF ((simp_face a).mem f i) ((simp_face b).mem g j), dif_pos s]
    obtain ⟨p, q⟩ := s.choose_spec
    generalize s.choose = y at p q
    rw [u.inj x (S.map f g y) (by rw [(u.map ..).1, p, hf]) (by rw [(u.map ..).2, q, hg]), ← h.nat f g y, map_ev (ev (gen U k a b))]
    refine (map_ev (AddMonoidHom.mk' (fun F : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] N => F _ _) fun _ _ => rfl) ..).trans
      (ev_congr (mem_sp_and (o y ⟨p ▸ increasing_range i, q ▸ increasing_range j⟩) (h.into (rg i) (rg j) y (by simp [p, q]))) fun z hz => ?_)
    rw [ev_of, gen, (v.map ..).1, (v.map ..).2, ← (simp_face a).comp f hz.1.1 hz.2.1, ← (simp_face b).comp g hz.1.2 hz.2.2]
    rfl
  refine ⟨_, G, fun n z hz => u.le n ((DifferentialGrading.X (n + e)).comap (lift F ∘ₗ σ).toAddMonoidHom) (fun x hx r a b => ?_) hz⟩
  change (lift F ∘ₗ σ) _ ∈ DifferentialGrading.X (n + e)
  rw [G x hx]
  exact ev_mem (mem_sp_and (o x hx) (rk x)) fun y hy => by simpa [hy.2, r] using v.mem y hy.1 a b

theorem exists_chain (h : Chain S U T) (o : Keeps S U T) (u : Real S m) (v : Real U k) : ∃ f : M →ₗ[R] N, Gives S U m k f T ∧ IsHom 0 f := by
  obtain ⟨f, G, D⟩ := exists_formula h.toFormula o u v 0 h.rk
  refine ⟨f, G, D, u.ext (d.comp f.toAddMonoidHom) (f.toAddMonoidHom.comp d) fun x hx a b => ?_⟩
  change d (f _) = f (d _)
  rw [G x hx, u.d_gen x hx, v.d_gen.ev (o x hx), G.ev (u.bd x hx), h.bd]

theorem chain_htpy {T} (h : Chain S S T) (o : Keeps S S T) (u : Real S m) (f : M →ₗ[R] M) (hf : Gives S S m m f T) : Htpy R 0 f id := by
  have F : Formula S S (hh S.toModel S.toModel S.hd fun x => T x - of x) :=
    ⟨fun s t => hh_mem _ (S.bd_in s t) (fun x m => S.cone_in s t _ (m.1 (S.hd_mem x).1) (m.2 (S.hd_mem x).2))
      fun x m => sub_mem (h.into s t x m) (of_mem m),
    fun f g => natural_hh _ _ (S.bd_nat f g) (fun x => by rw [S.head_map₂]; apply S.cone_nat) fun x => by simp [h.nat f g x]⟩
  have K : Keeps S S (hh S.toModel S.toModel S.hd fun x => T x - of x) := S.toModel.ind fun x ih hx => by
    have r : S.p x ⊆ S.p x ∧ S.q x ⊆ S.q x := by simp
    rw [coneHomotopy_eq]
    exact ev_mem (mem_sp_and (sub_mem (sub_mem (o x hx) (of_mem hx)) (ev_mem (mem_sp_and (S.bd_rk x) (u.bd x hx)) fun y hy => ih y hy.1 hy.2))
      (sub_mem (sub_mem (h.into _ _ x r) (of_mem r)) (ev_mem (S.bd_in _ _ x r) (F.into _ _)))) fun y hy => u.cone x y hx hy.1 hy.2.1 hy.2.2
  obtain ⟨H, hH, deg⟩ := exists_formula F K u u 1 (hh_mem_sp_rk_succ _ fun x => sub_mem (h.rk x) (of_mem rfl))
  refine ⟨H, deg, u.ext (f.toAddMonoidHom - .id M) (d.comp H.toAddMonoidHom + H.toAddMonoidHom.comp d) fun x hx a b => ?_⟩
  change f _ - gen S m a b x = d (H _) + H (d _)
  rw [hf x hx, hH x hx, u.d_gen x hx, u.d_gen.ev (K x hx), hH.ev (u.bd x hx), boundary_coneHomotopy _ (by simp [h.bd, ev_sub]) (by simp [h.ε])]
  simp

theorem chain_isEquiv {T'} (h : Chain S U T) (h' : Chain U S T') (o : Keeps S U T) (o' : Keeps U S T') (u : Real S m) (v : Real U k)
    (f : M →ₗ[R] N) (hf : Gives S U m k f T) : Ch.IsEquiv R 0 f := by
  obtain ⟨g, hg, a⟩ := exists_chain h o u v
  obtain rfl : f = g := LinearMap.ext (u.ext f.toAddMonoidHom g.toAddMonoidHom fun x hx a b => (hf x hx a b).trans (hg x hx a b).symm)
  obtain ⟨f', hf', b⟩ := exists_chain h' o' v u
  refine ⟨a, f', b, chain_htpy (h'.comp h) (fun x hx => ev_mem (o x hx) o') u (f' ∘ₗ f) fun x hx a b => ?_,
    chain_htpy (h.comp h') (fun x hx => ev_mem (o' x hx) o) v (f ∘ₗ f') fun x hx a b => ?_⟩
  · rw [LinearMap.comp_apply, hf x hx, hf'.ev (o x hx)]
  · rw [LinearMap.comp_apply, hf' x hx, hf.ev (o' x hx)]
end

theorem good_diag {x} : Good (diag ℕ ℕ) x ↔ Inc x.l := by
  simp only [Good, diag_p, diag_q, Inc, List.pairwise_map, ← List.pairwise_and_iff]; rfl

theorem b₁_good {r} (h : Inc r) : b₁ r ∈ sp (Good (diag ℕ ℕ)) := b₁_mem fun _ e => good_diag.2 (e ▸ h)
theorem b₂_good {s t} (h : Inc s) (k : Inc t) : b₂ s t ∈ sp (Good (pair ℕ ℕ)) := b₂_mem (by rintro _ _ rfl rfl; exact ⟨h, k⟩)

theorem l_inj {x y : NonemptySimplex X} (h : x.l = y.l) : x = y := by cases x; cases y; cases h; rfl
theorem exists_simplex_eq_range (n) : ∃ x : NonemptySimplex ℕ, x.l = rg n ∧ x.tl.length = n := ⟨⟨0, _⟩, List.range_succ_eq_map.symm, by simp⟩

theorem real_pair : Real (pair ℕ ℕ) (TensorProduct.mk R (MooreTotalModule A) (MooreTotalModule B)) where
  bd x h := sub_mem (cob_mem_sublist fun _ u => b₂_good (h.1.sublist u) h.2) (zsmul_mem (cob_mem_sublist fun _ u => b₂_good h.1 (h.2.sublist u)) _)
  cone x y h k u v := add_mem (b₂_good (.cons (fun _ m => h.1.rel_head (u m)) k.1) k.2)
    (zsmul_mem (b₂_good (List.pairwise_singleton ..) (.cons (fun _ m => h.2.rel_head (v m)) k.2)) _)
  map _ _ _ := ⟨rfl, rfl⟩
  inj _ _ a b := Prod.ext (l_inj a) (l_inj b)
  std _ i j _ _ := let ⟨x, a, _⟩ := exists_simplex_eq_range i; let ⟨y, b, _⟩ := exists_simplex_eq_range j; ⟨(x, y), a, b⟩
  realizationIsDifferentialGraded := (Tot.isDifferentialGraded_tot _).tensor (Tot.isDifferentialGraded_tot _)
  sect := ⟨.id, fun _ _ _ _ => rfl⟩
  mem x h a b := tmul_mem ((simp_face a).mem' h.1 x.1.len) ((simp_face b).mem' h.2 x.2.len) rfl
  le n P h := X_le (Tot.isDifferentialGraded_tot _) (Tot.isDifferentialGraded_tot _) P fun i j e a ha b hb => by
    obtain ⟨x, p, rfl⟩ := exists_simplex_eq_range i
    obtain ⟨y, q, rfl⟩ := exists_simplex_eq_range j
    simpa [gen, p, q, face_range₂ ha, face_range₂ hb] using h (x, y) (by simp [Good, p, q, increasing_range]) e a b
  d_gen x h a b := by
    refine (d_tmul (Tot.isDifferentialGraded_tot _) (Tot.isDifferentialGraded_tot _) ((simp_face a).mem' h.1 x.1.len) _).trans ?_
    rw [(simp_face a).d_eq h.1, (simp_face b).d_eq h.2]
    change (TensorProduct.mk R _ _).flip _ _ + _ • TensorProduct.mk R _ _ _ _ =
      ev (fun x : NonemptySimplex ℕ × NonemptySimplex ℕ => face x.1.l a ⊗ₜ[R] face x.2.l b) (cob₂ b₂ x.1.l x.2.l)
    rw [map_cob, map_cob, map_cob₂]
    simp [ev_b₂ (fun s t => face s a ⊗ₜ[R] face t b) (by simp) (by simp), cob₂, NonemptySimplex.len, pow_succ]

theorem exists_diag (n) : ∃ x, (diag ℕ ℕ).p x = rg n ∧ (diag ℕ ℕ).q x = rg n ∧ (diag ℕ ℕ).rk x = n := by
  obtain ⟨x, p, q⟩ := exists_simplex_eq_range n
  exact ⟨x.map fun i => (i, i), by simp [p, Function.comp_def], by simp [p, Function.comp_def], (List.length_map _).trans q⟩

theorem real_diag (μ : Pair A B C) (t : ∀ n, IsTensorProduct (μ.mul n)) : Real (diag ℕ ℕ) μ.lev where
  bd x h := cob_mem_sublist fun _ u => b₁_good ((good_diag.1 h).sublist u)
  cone x y h k u v := b₁_good (.cons (fun _ m => ⟨h.1.rel_head (u (List.mem_map_of_mem m)), h.2.rel_head (v (List.mem_map_of_mem m))⟩) (good_diag.1 k))
  map _ _ _ := by simp
  inj x y a b := l_inj ((List.zip_of_prod a b).trans (List.zip_of_prod rfl rfl).symm)
  std x i j a b := by
    obtain rfl : i = j := by simp at a b; omega
    exact (exists_diag i).imp fun _ h => ⟨h.1, h.2.1⟩
  realizationIsDifferentialGraded := Tot.isDifferentialGraded_tot _
  sect := ⟨simplicialTotalDesc fun n => (t _).lift ((TensorProduct.mk R _ _).compl₁₂ (sof A n) (sof B n)), fun x h a b => by
    obtain ⟨y, hy⟩ := exists_sof ((simp_face a).mem' h.1 ((List.length_map _).trans x.len))
    obtain ⟨z, hz⟩ := exists_sof ((simp_face b).mem' h.2 ((List.length_map _).trans x.len))
    rw [gen, ← hy, ← hz, μ.lev_sof, simplicialTotalDesc_sof, IsTensorProduct.lift_eq]; rfl⟩
  mem x h a b := (μ.simp_cross (simp_face a) (simp_face b)).mem' (good_diag.1 h) x.len
  le n P h z hz := by
    obtain rfl | ⟨n, _, rfl, -⟩ := Tot.mem_cases hz
    · exact zero_mem _
    obtain ⟨z, rfl⟩ := exists_sof hz
    obtain ⟨x, p, q, r⟩ := exists_diag n
    refine (t _).inductionOn (motive := fun z => sof C n z ∈ P) z (fun a b => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
    have := h x ⟨p ▸ increasing_range n, q ▸ increasing_range n⟩ (by rw [r]) (sof A n a) (sof B n b)
    rwa [gen, p, q, face_range₂ (sof_mem ..), face_range₂ (sof_mem ..), μ.lev_sof] at this
  d_gen x h a b := by
    refine ((μ.simp_cross (simp_face a) (simp_face b)).d_eq (good_diag.1 h)).trans (.trans ?_ (map_cob (ev _) b₁ x.l).symm)
    congr 1
    ext (_ | _)
    · simp [b₁]
    · exact (ev_of (gen (diag ℕ ℕ) μ.lev a b) ⟨_, _⟩).symm

theorem Pair.isEquiv (μ : Pair A B C) (t : ∀ n, IsTensorProduct (μ.mul n)) : Ch.IsEquiv R 0 (lift μ.shuffle) := by
  have aw {m : List (ℕ × ℕ) → List (ℕ × ℕ) → Models.Fr (NonemptySimplex ℕ × NonemptySimplex ℕ)} {S : AddSubgroup _} {s} (h : ∀ t u, t.Sublist s → u.Sublist s → m t u ∈ S) : AlexanderWhitney m s ∈ S := by
    induction s generalizing m with
    | nil => exact zero_mem _
    | cons x s ih => exact add_mem (h _ _ (by simp) (by simp)) (ih fun t u a b => h _ _ (a.cons_cons x) (b.cons x))
  refine chain_isEquiv (chain_eilenbergZilber ℕ ℕ) (chain_alexanderWhitney ℕ ℕ) (fun x h => shuffle_mem_of_inc h.1 h.2 fun _ i _ _ => b₁_good i)
    (fun x h => aw fun _ _ a b => b₂_good (h.1.sublist (a.map _)) (h.2.sublist (b.map _))) real_pair (real_diag μ t) _ fun x h a b => ?_
  refine (μ.shuffle_simp (simp_face a) (simp_face b) h.1 h.2).trans (.trans ?_ (map_eilenbergZilber₂ (ev _) b₁ ..).symm)
  congr 1
  ext (_ | _)
  · simp [b₁]
  · exact (ev_of (gen (diag ℕ ℕ) μ.lev a b) ⟨_, _⟩).symm

end ArtinAllFields.GammaSpaceModel.EilenbergZilber
